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

## 3. Discovered Defects & Mechanized Counterexamples

Formal verification uncovered **three real defects** in the current Java implementation of `GCCRDT` (plus a downstream serialization divergence), all of which were both **mechanized in Lean 4** and **reproduced live on the JVM**:

### Defect H7 + H6 (Protocol-Level Asymmetry: Dangling External `originRight` → Serialization Divergence)
- **Location**: [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L124) (`o.getLeftRefrencer() < 2`) and [L144-L159](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L144-L159)
- **Why it happens**: While `originLeft` locality holds under `rightRef < 2` (proven in `originLeft_locality_theorem`), the symmetric property **fails** for `originRight` because a concurrent lower-client-ID item `R` with the same `originLeft` can interpose between `v` and `v.originRight = c` without pointing to `c`!
- **Minimal 6-Item Counterexample** (mechanized in `bug_H7_dangling_originRight_outside_group`, reproduced on JVM):
  1. Level 0 base: `a (0-1, oL=null, oR=null)`, `d (0-2, oL=a, oR=null)`.
  2. Level 1 insertions:
     - `c (3-1, oL=a, oR=d)` → `lv=1`
     - `v (1-1, oL=a, oR=c)` → `lv=1`, increments `c.leftRef = 1`
     - `R (2-1, oL=a, oR=d)` → `lv=1` (interposes between `v` and `c` because `1 < 2 < 3`!)
     - `e (3-2, oL=c, oR=d)` → `lv=1`, increments `c.rightRef = 1`
  3. Converged order: `a, v, R, c, e, d`. Delete `R` and `c`.
  4. `GC(R, e)` runs: `c` satisfies `isGarbageCollectable = true`, `levelBase = false`, `leftRef = 1 < 2`, `rightRef = 1 < 2` → **`c` is physically unlinked and removed from `VersionVectors`**, while alive item `v` (strictly **outside** `[R, c, e]`) still holds **`v.originRight = c`**!
  5. **Downstream Divergence (Bug H6)**: Serializing and deserializing this GC'd replica via `VersionVectors.serialize()` (`DocumentEntity.saveFile`/`loadFile` or `shareCRDT`) turns `"aved"` into **`"aedv"`** (reproduced live on JVM), because `v.originRight` binds to an unlinked `isGC = true` placeholder so `CRDT.integrate` scans past `e` and `d` to `null`.
- **Verified Fix**: Change [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L124) from `o.getLeftRefrencer() < 2` to `o.getLeftRefrencer() == 0` (proven sound in `safe_removable_no_originRight_references` and `fix_H7_prevents_dangling_originRight_on_example`), **or** track/rewire external `originRight` references explicitly.

### Defect H4b (Multi-Group `recover()` Off-By-One Self-Loop Corruption)
- **Location**: [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L257)
  ```java
  latestCounter += deleteGroup.gcItems.size() - 1;
  ```
- **Why it happens**: `leftDelim_disjoint_rightDelim` proves two delete groups can never share an endpoint item (`R₁ ≠ L₂`), so `recoveredItems` stores `g₁.size() + g₂.size()` distinct items. Subtracting `1` shifts Group 2's restoration indices left by 1, overwriting Group 1's right delimiter (`i3`) with Group 2's left delimiter's origin (`i4.originLeft = i3`, creating a **self-loop `i3.originLeft == i3`**!) and leaving Group 2's right delimiter (`i6`) un-restored.
- **Evidence**: Mechanized in `bug_H4b_multigroup_recover_self_loop` and reproduced live on JVM (`i3.originLeft=1-3`, `i6.originLeft=1-4` instead of `1-2`, `1-5`).
- **Fix**: Change line 257 to `latestCounter += deleteGroup.gcItems.size();`.

### Defect H4a (`ConcurrentModificationException` / `IndexOutOfBoundsException` in `recover()`)
- **Location**: [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L175-L184)
  ```java
  for (CRDTItemSerializable i : deleteGroup.gcItems) {
      ...
      deleteGroup.gcItems.remove(i);
  ```
- **Why it happens**: Removing from `deleteGroup.gcItems` inside an enhanced `for`-each loop throws `java.util.ConcurrentModificationException` (or, for the second-to-last element in `ArrayList`, silently skips the last element and triggers `IndexOutOfBoundsException` on line 221).
- **Evidence**: Reproduced live on JVM (both `IndexOutOfBoundsException` on a 3-element group and `ConcurrentModificationException` on a 4-element group).
- **Fix**: Iterate with an explicit `Iterator<CRDTItemSerializable>` and call `it.remove()`.

---

## 4. Summary of Happy-Path & Formal Verification Status

- **Base `CRDT.java`**: **Verified 1:1 with `LeanYjs`** (both formally in Lean 4 and differentially across 500 randomized multi-agent scenarios / 6,732 ops).
- **Centralized-Server GC Optimization (Algorithmic Design)**: The hierarchical `level` + `levelBase` + `rightReferencer` locality invariant is **mathematically sound for `originLeft`** (machine-checked in `originLeft_locality_theorem`), and the full centralized GC + Recovery protocol **satisfies Strong Eventual Consistency** (`centralized_gc_sec_convergence`, plus 100/100 happy-path JVM simulation scenarios reclaiming 275 interior tombstones) once the three concrete implementation/guard fixes above (`H4a`, `H4b`, and `H7`: `leftRef == 0`) are applied.
