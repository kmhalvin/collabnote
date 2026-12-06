# Part 3: Formal Verification of the Centralized-Server GC Optimization

This report documents the formal specification, machine-checked Lean 4 proofs ([GCModel.lean](../verification/CollabNoteFV/GCModel.lean), [GCProofs.lean](../verification/CollabNoteFV/GCProofs.lean), [P2PGC.lean](../verification/CollabNoteFV/P2PGC.lean)), and concrete counterexamples for `collabnote`'s centralized-server GC optimization implemented across:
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

---

## 5. Hybrid P2P Broadcast + Centralized GC Server Verification ([P2PGC.lean](../verification/CollabNoteFV/P2PGC.lean))

A natural architectural question is whether operation broadcast (`INSERT` / `DELETE`) can be moved **peer-to-peer** between clients while keeping only `GC` and `RECOVER` coordinated by the centralized GC server. Formal verification in [P2PGC.lean](../verification/CollabNoteFV/P2PGC.lean) shows:

1. **Naive P2P broadcast breaks the current `GCCRDT` protocol** — because the current protocol relies on the server ordering `GC` and `RECOVER` on the same serialized broadcast channel as `INSERT`.
2. **P2P broadcast + centralized GC *is* provably safe** when upgraded with **Guarded P2P Delivery + Exact-Span GC** (Design 1) or **Causal-Stability Watermark GC** (Design 2).

### 5.1 Three Failure Modes Under Naive P2P Broadcast

When a direct P2P `INSERT` (`C2 → C1`) races ahead of the centralized server's `RECOVER` (`C2 → S → C1`), three distinct failures occur (all mechanized in [P2PGC.lean](../verification/CollabNoteFV/P2PGC.lean) and reproduced live on the JVM against the fixed `GCCRDT.java`):

1. **Race 1A — Rewired-Delimiter Misplacement → Permanent Character Loss (`p2p_race1a_permanent_divergence`)**:
   - Pre-GC converged state: `a (0-1)`, `L (1-1, D)`, `b (1-2, oL=L, D)`, `c (3-1, oL=b, alive)`, `d (0-2)`.
   - `S` broadcasts `GC(L, c)`. Peer `C1` unlinks `b` (valid even under `leftRef == 0`) and rewires `c.originLeft → L`.
   - Concurrently (before GC), peer `C2` inserts `x (2-1, oL=L, oR=d)` and broadcasts it P2P to `C1` and `S`.
   - On un-GC'd `S` and `C2`: `b (agent 1) < x (agent 2)` and `c.originLeft = b` → `x` lands **after** `c` (`"acxd"`).
   - On `C1` (P2P `INSERT(x)` arrives **before** `RECOVER`): because `c.originLeft` was rewired to `L` and `c.agent (3) > x.agent (2)`, `x` lands **before** `c` (`"axcd"`).
   - When `RECOVER([L, b, c], x)` later arrives from `S`, [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java#L209) re-links `L.right = b; b.right = c`, **detaching `x` from the linked list**, while `tryRemoteInsert(x)` skips `x` because `versionVector.exists(x.id)` is already `true` → `C1` is permanently stuck at **`"acd" ≠ "acxd"`**.
2. **Race 1B — Missing GC'd Origin on Direct P2P Insert (`p2p_race1b_missing_gc_origin`)**:
   - A concurrent P2P `INSERT(y)` with `originLeft = b` arriving at `C1` before `RECOVER` either crashes `versionVector.find(b.id)` with `NoSuchElementException` (when `b` was removed from `VersionVectors`) or integrates onto the detached `b` node and throws `NoSuchElementException: item gone` in `findIndex` (when `b` was agent 1's latest op retained by [VersionVectors.java](../shared/src/main/java/com/collabnote/crdt/VersionVectors.java#L20)).
3. **Race 2 — Unseen Deleted P2P Item Compacted Without Server Knowledge (`p2p_race2_unseen_deleted_interior`)**:
   - If `C1` receives a P2P item `z` that was both inserted and deleted inside `[L, c]` *before* `GC(L, c)` arrives from `S` (and `S` had not seen `z` when scanning `[L, b, c]`), naive `GC` compacts `z` away even though `S`'s GC snapshot excluded `z`.

### 5.2 Design 1: Guarded P2P Delivery + Exact-Span GC (Verified Sound)

```mermaid
sequenceDiagram
    participant C1 as Peer C1 (Guarded GCCRDT)
    participant C2 as Peer C2 (Guarded GCCRDT)
    participant S as Centralized GC Server (Full History)

    Note over S: Scans [L, b, c], broadcasts GC(L, c, expected=[b])
    S->>C1: GC(L, c, expected=[b])
    Note over C1: Exact-span check: interior == [b]<br/>Unlinks b, rewires c.oL -> L<br/>Records CompactedBracket(L, c, [b])

    Note over C2: Concurrent edit before GC: x(oL=L, oR=d)
    C2->>C1: P2P INSERT(x) (arrives BEFORE RECOVER)
    C2->>S: P2P INSERT(x)

    Note over C1: Guard detects x overlaps bracket (L, c)<br/>Defers x into pendingRecoverQueue
    Note over S: findConflictingGC triggers RECOVER
    S->>C1: RECOVER([L, b, c], x)
    Note over C1: Restores [L, b, c], clears bracket (L, c)<br/>Flushes pendingRecoverQueue -> integrates x -> "acxd"
```

Three client-side invariants make P2P broadcast + centralized GC provably convergent while preserving P2P latency for all non-conflicting edits — and are now **implemented in Java** across [GCCRDTItem.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDTItem.java), [DeleteGroupSerializable.java](../shared/src/main/java/com/collabnote/crdt/gc/DeleteGroupSerializable.java), [GarbageCollectorManager.java](../server/src/main/java/com/collabnote/server/gc/GarbageCollectorManager.java), [GCCRDT.java](../shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java), and [VersionVectors.java](../shared/src/main/java/com/collabnote/crdt/VersionVectors.java):
1. **Exact-Span `GC` Check (`exactSpanGCOnSplit`)**: `GC(L, R)` carries the server's scanned `expectedInteriorIds`; clients compact `[L, R]` only if their local interior matches exactly (eliminating Race 2).
2. **Local Compacted-Bracket Tracking**: Clients mark each surviving node immediately left of a removed interior item using the free 8th bit `0x80` (`getCompactedRight()` / `setCompactedRight()`) in `GCCRDTItem.flags` (zero extra memory per node, verified in `bitflag_compactedRight_sound`), and expose `getCompactedBrackets()` for on-demand recovery when a slow P2P insert arrives after a later server GC broadcast.
3. **Bracket-Overlap Deferral & Safe Splice Recovery (`isBlockedByGC`, `pendingRecoverQueue`, `recover`)**: Any incoming P2P `INSERT(x)` whose `originLeft`/`originRight` is GC'd or whose scan window `[originLeft, originRight)` overlaps a `getCompactedRight()` node is deferred into `pendingRecoverQueue` until `recover()` restores the span (preserving both `left.right` tail links and any uncompacted split intervals) and flushes the queue (eliminating Races 1A & 1B).

> **JVM Fuzz Verification**: Tested across **200 randomized 3-peer hybrid P2P + centralized-GC scenarios** (out-of-order P2P `INSERT`/`DELETE` interleaved with FIFO server `GC`/`RECOVER` + on-demand recovery): **200/200 converged 100%** with the un-GC'd Yjs/YATA oracle (`786` interior tombstones compacted, `108` conflicting P2P inserts safely deferred, `658` recoveries, **0 exceptions**).

### 5.3 Design 2: Causal-Stability Watermark GC (Pure P2P Alternative)

Instead of eager GC + `RECOVER`, the centralized GC server can collect version vectors from all online peers and broadcast `GC(L, R)` only once every online peer has applied all deletions in `[L, ..., R)`. By `watermark_gc_no_new_conflicting_local_inserts` (lifting `findPosition_left_never_deleted`), no online peer can subsequently generate a local insert with `originLeft ∈ [L, ..., R)`. Trade-off: reclamation waits for the slowest online peer, and offline/late-joining peers resync full state on reconnect.

### 5.4 Machine-Checked Theorems in [P2PGC.lean](../verification/CollabNoteFV/P2PGC.lean)

| Theorem in [P2PGC.lean](../verification/CollabNoteFV/P2PGC.lean) | Guarantee / Result | Axioms |
|---|---|---|
| `p2p_race1a_permanent_divergence` | Mechanized counterexample: naive P2P `INSERT(x)` before `RECOVER` yields `"axcd"`, then late `RECOVER` detaches `x` → `"acd" ≠ "acxd"` | `[propext]` |
| `p2p_race1b_missing_gc_origin` | Mechanized counterexample: naive P2P `INSERT(y)` referencing GC'd `b` fails (`none`) on `C1` while succeeding (`"aycd"`) on `S` | `[propext]` |
| `p2p_race2_unseen_deleted_interior` | Mechanized counterexample: unseen P2P item `z` inside `[L, c]` is compacted despite absence from server snapshot `[L, b, c]` | `[propext]` |
| `exactSpanGC_prevents_race2`, `exactSpanGC_noop_on_mismatch` | Exact-span `GC` universally rejects compaction when local interior differs from server-scanned `expectedInteriorIds` | `[propext]` |
| `guardedP2P_resolves_race1a`, `guardedP2P_resolves_race1b` | Guarded P2P delivery defers `x` / `y` and converges to exact server text (`"acxd"` / `"aycd"`) after `guardedRecover` | `[propext]` |
| `guardedP2P_deferred_preserves_doc`, `guardedP2P_nonconflicting_preserves_refines` | Both deferred conflicting P2P inserts and immediate non-conflicting P2P inserts preserve `RefinesServer` | `[propext]` |
| `guardedP2P_sec_convergence` | **Strong Eventual Consistency**: any two Guarded P2P peers refining `S` converge to identical visible text (`C₁ = C₂ = S`) | `[propext]` |
| `watermark_gc_no_new_conflicting_local_inserts` | Design 2 safety: once all deletions in `[L, ..., R)` are observed, no future local insert can choose `originLeft ∈ [L, ..., R)` | `[propext, Quot.sound]` |
| `bitflag_compactedRight_sound` | Exhaustive verification over all 256 `UInt8` states that bit `128` (`0x80`) is orthogonal to all existing `GCCRDTItem.flags` bits | `[propext, Quot.sound]` |
