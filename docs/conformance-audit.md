# Part 2: 1:1 Conformance Audit of `collabnote` vs. GROUP 2016 Paper & Yjs

This report evaluates whether `collabnote`'s base CRDT implementation is 1:1 with the GROUP 2016 YATA paper ([GROUP2016-_6_.pdf](https://files.gitter.im/y-js/yjs/yCYx/GROUP2016-_6_.pdf), Sections 3.1–3.6) and with the verified Yjs ([`iasakura/lean-yjs`](https://github.com/iasakura/lean-yjs) / [`josephg/reference-crdts`](https://github.com/josephg/reference-crdts)) specification.

## 1. Component-by-Component Conformance Matrix

| Paper Section / Feature | `collabnote` Source | Classification | Detailed Findings |
|---|---|---|---|
| **Sec. 3.1 — Unique IDs** `(userid, counter)` | [CRDTID.java](../shared/src/main/java/com/collabnote/crdt/CRDTID.java), [CRDT.java](../shared/src/main/java/com/collabnote/crdt/CRDT.java#L140-L147) | **Exact Match (Minor Note)** | Uses `(agent, seq)` with 1-based monotonic `seq = versionVector.get(agent) + 1`. Deletes reuse the target insert's ID rather than incrementing `seq` (matching Yjs/`LeanYjs`). Minor Java caveat: `CRDTID.equals(CRDTID)` overloads rather than overrides `Object.equals(Object)` and lacks `hashCode()`. |
| **Sec. 3.1 — Linked List & Delimiters** | [CRDTItem.java](../shared/src/main/java/com/collabnote/crdt/CRDTItem.java) | **Verified Yjs Extension** | Stores both `originLeft` and `originRight` (not just `origin` as in the paper), plus mutable `left`/`right`/`isDeleted`/`content`. Uses `null` boundaries instead of sentinel nodes — proven equivalent to `YjsPtr.first`/`YjsPtr.last`. |
| **Sec. 3.2–3.4 — Conflict Resolution (`integrate`)** | [CRDT.java](../shared/src/main/java/com/collabnote/crdt/CRDT.java#L306-L373) | **Verified Yjs Extension (1:1 with `LeanYjs`, diverges from buggy Paper Listing 3.4)** | Explicitly implements `josephg/reference-crdts` Yjs integration (`itemsBeforeOrigin`, `conflictingItems`, `originRight` early-break). Machine-checked 1:1 equivalence with `LeanYjs.findIntegratedIndex` (`collabnote_eq_leanYjs_universal` in [YjsBaseline.lean](../verification/CollabNoteFV/YjsBaseline.lean)) and **100% agreement across 500 randomized differential scenarios (6,732 ops)**. Resolves Paper Listing 3.4's non-convergence bug. |
| **Sec. 3.5 Fig. 4 — Tombstone Insertion Placement** | [CRDT.java](../shared/src/main/java/com/collabnote/crdt/CRDT.java#L116-L138) | **Exact Match (Single-Char)** | `findPosition(index)` always stops immediately after the `index`-th non-deleted item (or `null` when `index == 0`), so `originLeft` is **never** a deleted item (proven in `findPosition_left_never_deleted`). |
| **UI Multi-Character Inserts** | [CRDTDocument.java](../client/src/main/java/com/collabnote/client/ui/document/CRDTDocument.java#L118-L123), [CRDT.java](../shared/src/main/java/com/collabnote/crdt/CRDT.java#L128-L138) | **Defect (D1)** | `CRDTDocument.insertUpdate` inserts pasted multi-character strings as a **single** `CRDTItem`, while `findNextPosition`, `findIndex`, and `localDelete` count `1` per `CRDTItem` rather than `item.content.length()`. Safe for single-character typing/benchmarks; desynchronizes indices on multi-character paste. |
| **Sec. 3.6 — Causal Delivery Queue** | [CRDT.java](../shared/src/main/java/com/collabnote/crdt/CRDT.java#L199-L255) | **Exact Match (Base CRDT)** | `tryRemoteInsert` buffers out-of-order operations in `insertQueue` until per-agent sequence `versionVector.get(agent) == seq - 1` and both `originLeft`/`originRight` exist; `deleteQueue` buffers deletes arriving before their corresponding insert. |
| **Sec. 3.6 — Offline / Late-Join Sync** | [ClientHandler.java](../server/src/main/java/com/collabnote/server/socket/ClientHandler.java#L100-L124), [CollaborationRepository.java](../client/src/main/java/com/collabnote/client/data/CollaborationRepository.java#L60-L116), [TextEditorViewModel.java](../client/src/main/java/com/collabnote/client/viewmodel/TextEditorViewModel.java#L260-L264) | **Divergence (D2)** | Paper Sec. 3.6 exchanges compact state vectors and sends only missing operations. `collabnote` instead resets the reconnecting client's replica (`createCRDTReplica()`), uploads the client's `operationBuffer` (sending buffered deletes as `Type.INSERT` which relies on `CRDT.java:201` redirect), and downloads the server's **entire** serialized `VersionVectors`. |
| **Sec. 3.5 — Two-Buffer Timed GC Baseline** | [TCRDT.java](../shared/src/main/java/com/collabnote/crdt/time/TCRDT.java) | **Paper Timed-GC Baseline + Local Implementation Bugs (T1–T3)** | Implements a 15s-tick timed GC baseline (note: cross-replica inconsistency / late-join breakage after timeout $t$ is an **expected risk** acknowledged in Paper Sec. 3.5). Distinct from that expected sync risk, `TCRDT.java` has 3 local implementation issues detailed below. |

---

## 2. Differential Verification Results (`CRDT.java` vs. `LeanYjs`)

We compiled `shared/src/main/java` with OpenJDK 17 (`javac 17.0.10`) and ran a differential test harness comparing `CRDT.java` directly against an independent reference implementation of `LeanYjs.findIntegratedIndex`:

- **Paper Listing 3.4 Counterexample**: `CRDT.java` converged to `"cab"` across all 3 causal delivery orders (`[a,b,c]`, `[a,c,b]`, `[c,a,b]`).
- **Randomized Multi-Agent Fuzzing**: **500 scenarios**, 3–5 concurrent agents per scenario, **6,732 total insert/delete operations**, with random out-of-order network delivery (exercising `insertQueue` and `deleteQueue`).
- **Result**: **500 / 500 passed (100%)** — every replica converged not only to the exact same visible string, but to the **exact same internal linked-list ID sequence** as `LeanYjs`.

---

## 3. Notes & Local Implementation Bugs in `TCRDT.java` (Paper Sec. 3.5 Timed-GC Baseline)

> **Expected Paper Trade-Off (Sec. 3.5)**: As documented in the GROUP 2016 YATA paper, time-based GC inherently risks inconsistency and breaks late-join when a replica is offline or unsynchronized beyond the timeout period $t$ (which motivates `collabnote`'s centralized-server GC optimization). The issues below are **local single-replica implementation bugs** in `TCRDT.java`, separate from that expected cross-replica sync risk:

1. **Bug T3 (Local Live-Tail Truncation, [TCRDT.java](../shared/src/main/java/com/collabnote/crdt/time/TCRDT.java#L37-L56) & [L77-L82](../shared/src/main/java/com/collabnote/crdt/time/TCRDT.java#L77-L82))**:
   - Even on a **single local replica** with no remote peers or sync delay, `scanDelimiter(CRDTItem p)` walks left while `p.left != null && p.left.isDeleted` **without checking whether `p` itself is deleted** (`if (!p.isDeleted) return p;`), and the timer then truncates `tail.right = null`.
   - **Live JVM Reproduction**: On a single replica, insert `"a"`, `"b"`, `"c"`, then delete `"a"` and `"b"` (leaving `"c"` **undeleted / alive** as `tail`). After idling, `scanDelimiter(tail)` walks past `"b"` to `"a"`, and truncating `tail.right` unlinks `"b"` **and the undeleted character `"c"`** (`visibleText` drops from `"c"` to `""`). Per Paper Sec. 3.5, only *deleted* insertions are eligible for GC.
2. **Bug T1 (Lock-Safety Race, [TCRDT.java](../shared/src/main/java/com/collabnote/crdt/time/TCRDT.java#L43-L56))**:
   - `lock.unlock()` is called on line 43 *before* mutating `tail.right.left = null`, `tail.right = null`, and `versionVector.remove(tailRight)` (lines 46–56), exposing the linked list and `versionVector` to concurrent races with `localInsert`/`remoteInsert`.
3. **Divergence T2 (Tail-Only Scan vs. General Two-Buffer GC, [TCRDT.java](../shared/src/main/java/com/collabnote/crdt/time/TCRDT.java#L35-L56))**:
   - `TCRDT` achieves a `2 × 15s = 30s` idle wait via the `changed` flag (tick 1 clears `changed`, tick 2 scans and immediately unlinks `tail.right`), and scans only backwards from `tail` rather than staging general deleted runs through two separate buffers as described in Paper Sec. 3.5.
