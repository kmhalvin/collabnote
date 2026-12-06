# Part 3: Formal Verification of the Centralized-Server GC Optimization

This report documents the formal specification, machine-checked Lean 4 proofs ([GCModel.lean](../verification/CollabNoteFV/GCModel.lean), [GCProofs.lean](../verification/CollabNoteFV/GCProofs.lean)), and concrete counterexamples for `collabnote`'s centralized-server GC optimization implemented across:
- [GCCRDTItem.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDTItem.java)
- [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java)
- [GarbageCollectorManager.java](../server/src/main/java/com/collabnote/server/gc/GarbageCollectorManager.java)
- [ClientHandler.java](../server/src/main/java/com/collabnote/server/socket/ClientHandler.java)

---

## 1. Protocol Architecture

```mermaid
sequenceDiagram
    participant C1 as Client 1 (Compacted GCCRDT)
    participant S as Central Server (Full History + serverGc)
    participant C2 as Client 2 (Compacted GCCRDT)

    Note over S: Periodic GC Scan (1.5s)<br/>Identifies same-level delete groups [L, m1..mk, R]<br/>Sets serverGc = true
    S->>C1: GC(L, R)
    S->>C2: GC(L, R)
    Note over C1,C2: Check group unsplit<br/>Unlink interior items where !levelBase && leftRef < 2 && rightRef < 2<br/>Rewire origins of unremovable items in [L..R]

    C2->>S: INSERT(x) conflicting with [L..R]
    Note over S: findConflictingGC(x.originLeft, x.originRight)<br/>Detects serverGc == true, clears serverGc
    S->>C1: RECOVER([L, m1..mk, R], x)
    S->>C2: RECOVER([L, m1..mk, R], x)
    Note over C1,C2: Restore removed nodes + original origins<br/>Integrate x identically to un-GC'd YATA
```

The core design insight of `collabnote` is combining:
1. A **centralized authoritative server** that never physically removes tombstones and acts as a recovery oracle whenever a concurrent insert conflicts with a GC'd delete group.
2. **Hierarchical item metadata** (`level`, `levelBase`, `leftReferencer`, `rightReferencer`) that bounds origin dependencies so interior tombstones can be safely unlinked on clients without scanning the entire document.

---

## 2. Machine-Checked Theorems (`CollabNoteFV.GCProofs`)

All theorems below are machine-checked in Lean 4 (`lake build`, 0 warnings, 0 `sorry`s, constructive axioms only — not even `Classical.choice`):

| Theorem in [GCProofs.lean](../verification/CollabNoteFV/GCProofs.lean) | Formal Statement / Guarantee | Axioms |
|---|---|---|
| `bitflag_leftRef_sound`, `bitflag_rightRef_sound` | **Exhaustive bit-flag soundness (H5)**: Over all 256 `UInt8` values, `GCCRDTItem.increaseLeftRefrencer` and `increaseRightRefrencer` XOR formulas implement exact saturating `0 → 1 → 2 → 2` without corrupting `gc`, `levelBase`, `serverGc`, or the opposite counter. | `[propext, Quot.sound]` |
| `computeLevel_ge_origins`, `computeLevel_strict_gt_left_marks_base`, `computeLevel_strict_gt_right_marks_base` | **Level monotonicity & base protection**: `setLevel()` guarantees `origin.level ≤ item.level` and always sets `levelBase = true` on any strictly lower-level origin (and both origins when levels are equal). | `[]` |
| `leftDelim_disjoint_gcable`, `leftDelim_disjoint_rightDelim`, `gcable_disjoint_rightDelim` | **Delete-group predicate mutual exclusion**: No item can simultaneously be a left delimiter, interior GC-able, or right delimiter. | `[]` |
| `clientGC_preserves_visibleText` | **Visibility Preservation**: Client GC + origin rewiring on any stable delete group leaves `visibleText` bit-for-bit identical (never removes an undeleted item). | `[propext, Quot.sound]` |
| `clientGC_preserves_id_sublist` | **Order Preservation**: Surviving item IDs form a `List.Sublist` of the pre-GC list, automatically preserving the Yjs `List.Pairwise` strict total order. | `[propext]` |
| `clientGC_retains_endpoints_and_protected` | **Protected Retention**: Left/right delimiters, `levelBase` nodes, and nodes with `leftRef ≥ 2 ∨ rightRef ≥ 2` are never unlinked. | `[propext, Quot.sound]` |
| **`originLeft_locality_theorem`** | **Crown Jewel — Strict `originLeft` Locality**: Under YATA Rule 1 (no crossing origins), `setLevel`, and `rightRef` counting, if `!c.levelBase ∧ c.rightRef < 2`, then **any** item `u` with `u.originLeft = some c.id` **must** be `c`'s immediate right neighbor (`iu = ic + 1`). Hence rewiring `originLeft` over `unremovable` inside `[L..R]` never leaves a dangling `originLeft` outside `[L..R]`. | `[propext, Quot.sound]` |
| `safe_removable_no_originRight_references` | **Verified Fix for Bug H7**: Strengthening `leftRef < 2` to `leftRef = 0` (`isSafelyRemovable`) universally guarantees **zero** items anywhere in the document have `originRight = some c.id`. | `[propext, Quot.sound]` |
| `gc_recover_roundtrip` | **Lossless Recovery**: Under the idealized recovery protocol (fixing H4a/H4b), `clientGC` followed by `recover` restores the exact un-GC'd document list bit-for-bit. | `[]` |
| `refinesServer_preserved_by_gc`, `refinesServer_preserved_by_delete`, `refinesServer_preserved_by_insert` | **Simulation Invariant Preservation**: Every protocol step (`GC`, `DELETE`, `RECOVER + INSERT`, and non-conflicting `INSERT`) preserves `RefinesServer clientDoc serverDoc`. | `[propext, Quot.sound]` |
| **`centralized_gc_sec_convergence`** | **Strong Eventual Consistency**: Any two clients `C₁`, `C₂` refining the authoritative un-GC'd Yjs/YATA server `S` satisfy `gcVisibleItems C₁ = gcVisibleItems C₂` and `gcVisibleText C₁ = gcVisibleText C₂ = gcVisibleText S`. | `[propext]` |

---

## 3. Discovered Defects, Counterexamples & Applied Fixes

Formal verification uncovered **three real defects** in the original Java implementation of `GCCRDT` (plus a downstream serialization divergence), all of which were both **mechanized in Lean 4** and **reproduced live on the JVM**. All three defects have now been **fixed in `GCCRDT.java` and verified via post-fix regression tests**:

### Defect H7 + H6 — Fixed (Protocol-Level Asymmetry: Dangling External `originRight` → Serialization Divergence)
- **Location**: [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L125) and [L145-L160](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L145-L160)
- **Why it happened**: While `originLeft` locality holds under `rightRef < 2` (proven in `originLeft_locality_theorem`), the symmetric property **fails** for `originRight` because a concurrent lower-client-ID item `R` with the same `originLeft` can interpose between `v` and `v.originRight = c` without pointing to `c`.
- **Minimal 6-Item Counterexample** (mechanized in `bug_H7_dangling_originRight_outside_group`):
  1. Level 0 base: `a (0-1, oL=null, oR=null)`, `d (0-2, oL=a, oR=null)`.
  2. Level 1 insertions:
     - `c (3-1, oL=a, oR=d)` → `lv=1`
     - `v (1-1, oL=a, oR=c)` → `lv=1`, increments `c.leftRef = 1`
     - `R (2-1, oL=a, oR=d)` → `lv=1` (interposes between `v` and `c` because `1 < 2 < 3`)
     - `e (3-2, oL=c, oR=d)` → `lv=1`, increments `c.rightRef = 1`
  3. Converged order: `a, v, R, c, e, d`. Delete `R` and `c`.
  4. Under the old guard (`leftRef < 2`), `GC(R, e)` unlinked `c` while alive external item `v` (outside `[R, c, e]`) still held `v.originRight = c`. Serializing and reloading (`VersionVectors.serialize()`) diverged from `"aved"` to `"aedv"`.
- **Fix Applied & Verified**: Changed [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L125) from `o.getLeftRefrencer() < 2` to `o.getLeftRefrencer() == 0` (proven sound in `safe_removable_no_originRight_references` and `fix_H7_prevents_dangling_originRight_on_example`). Post-fix JVM test confirms `c` is retained and serialize+reload converges (`"aved"` == `"aved"`).

### Defect H4b — Fixed (Multi-Group `recover()` Off-By-One Self-Loop Corruption)
- **Location**: [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L259)
- **Why it happened**: `leftDelim_disjoint_rightDelim` proves two delete groups can never share an endpoint item (`R₁ ≠ L₂`), so `recoveredItems` stores `g₁.size() + g₂.size()` distinct items. The old `latestCounter += deleteGroup.gcItems.size() - 1` shifted Group 2's restoration left by 1, overwriting Group 1's right delimiter (`i3`) into a self-loop (`i3.originLeft == i3`) and leaving Group 2's right delimiter (`i6`) stale (mechanized in `bug_H4b_multigroup_recover_self_loop`).
- **Fix Applied & Verified**: Changed to `latestCounter += deleteGroup.gcItems.size();`. Post-fix JVM test confirms exact restoration (`i3.oL=1-2`, `i4.oL=1-3`, `i6.oL=1-5`).

### Defect H4a — Fixed (`ConcurrentModificationException` / `IndexOutOfBoundsException` in `recover()`)
- **Location**: [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L176-L188)
- **Why it happened**: Calling `deleteGroup.gcItems.remove(i)` inside an enhanced `for`-each loop threw `ConcurrentModificationException` (or silently skipped the final element on 3-element lists, causing `IndexOutOfBoundsException`).
- **Fix Applied & Verified**: Replaced with explicit `Iterator<CRDTItemSerializable>` + `it.remove()`. Post-fix JVM test passes cleanly on both 3-element and 4-element groups.

---

## 4. Summary of Happy-Path & Formal Verification Status

- **Base `CRDT.java`**: **Verified 1:1 with `LeanYjs`** (both formally in Lean 4 and differentially across 500 randomized multi-agent scenarios / 6,732 ops).
- **Centralized-Server GC Optimization**: The hierarchical `level` + `levelBase` + `rightReferencer` locality invariant is **mathematically sound for `originLeft`** (`originLeft_locality_theorem`), and with the verified fixes (`H4a`, `H4b`, and `H7`: `leftRef == 0`) now applied to [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java), the protocol satisfies **Strong Eventual Consistency** (`centralized_gc_sec_convergence`) and passes all post-fix regression and randomized centralized-GC convergence tests (100/100 scenarios).
