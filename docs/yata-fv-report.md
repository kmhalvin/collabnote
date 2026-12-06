# Part 1: Formal Verification of Baseline YATA (GROUP 2016 Paper & `iasakura/lean-yjs`)

## 1. Audit of `iasakura/lean-yjs` (`YATA.lean` vs. `LeanYjs/`)

The reference repository [`iasakura/lean-yjs`](https://github.com/iasakura/lean-yjs) (Lean `v4.26.0-rc2`) was cloned, built (`lake build LeanYjs` — **544 jobs, 0 errors**), and axiom-audited.

### Critical Finding About `YATA.lean`
- **[`YATA.lean`](https://github.com/iasakura/lean-yjs/blob/main/YATA.lean) is NOT a formal verification.** It is a 100-line prototype implementation of the GROUP 2016 paper's Listing 3.4 pseudocode containing **zero theorems and zero proofs**.
- It also contains a transcription bug on line 75 (`compareOriginByIdx currentOrigin newOrigin items` instead of comparing `currentItem < newOrigin`) and scans from index `0` rather than the conflicting window `(left, right)`.

### Where the Actual Formal Verification Lives (`LeanYjs/`)
The complete, machine-checked Lean 4 verification lives in [`LeanYjs/`](https://github.com/iasakura/lean-yjs/tree/main/LeanYjs) and verifies the **Yjs** integration algorithm (informed by `integrateYjs` in [`josephg/reference-crdts`](https://github.com/josephg/reference-crdts), which is the exact same reference cited in `collabnote`'s [CRDT.java](../shared/src/main/java/com/collabnote/crdt/CRDT.java#L373)):

| Module / Theorem | What It Proves | Machine-Checked Axioms |
|---|---|---|
| `LeanYjs/Order/{Totality,Transitivity,Asymmetry}.lean` | `YjsLt'` is a strict total order on closed valid item sets | Standard Lean 4 axioms |
| `LeanYjs/Algorithm/Insert/Spec.lean` (`YjsStateInvariant_insert`) | Executable `findIntegratedIndex` / `integrate` preserves sortedness and `YjsStateInvariant` | Standard Lean 4 axioms |
| `LeanYjs/Algorithm/Commutativity/*.lean` | Conditional commutativity of insert/insert, insert/delete, delete/delete | Standard Lean 4 axioms |
| `LeanYjs/Network/Yjs/YjsNetwork.lean` (`YjsOperationNetwork_converge'`) | **Strong Eventual Consistency**: equal delivered operation sets under causal delivery converge to identical states regardless of delivery order | `[propext, Classical.choice, Quot.sound]` |
| `LeanYjs/Network/Yjs/Progress.lean` (`YjsOperationNetwork_progress`) | **Progress**: valid causal histories never fail during integration | `[propext, Classical.choice, Quot.sound]` |
| `LeanYjs/Indirect/` | Exact equivalence between direct recursive pointers and ID-based references (`YjsRef`) | Standard Lean 4 axioms |

Zero `sorry`s and zero custom axioms exist in `LeanYjs/`.

---

## 2. Formalization of the GROUP 2016 YATA Paper (`CollabNoteFV.YataPaper`)

In [YataPaper.lean](../verification/CollabNoteFV/YataPaper.lean), we formalized the GROUP 2016 paper ([GROUP2016-_6_.pdf](https://files.gitter.im/y-js/yjs/yCYx/GROUP2016-_6_.pdf), Nicolaescu et al.) directly in Lean 4:

| Paper Reference | Formalized Theorem in [YataPaper.lean](../verification/CollabNoteFV/YataPaper.lean) | Axioms |
|---|---|---|
| Sec. 3.3, Eq. (7) — Antisymmetry | `paper_eq7_antisymmetry` | `[propext, Quot.sound]` |
| Sec. 3.3, Case 2 Contradiction | `paper_sec33_case2_contradiction` | `[]` |
| Sec. 3.3, Eq. (8) — Transitivity | `paper_eq8_transitivity` | `[]` |
| Sec. 3.3, Eq. (9) — Totality | `paper_eq9_totality` | `[]` |
| Sec. 3.4, Listing 3.4 — Non-Convergence Counterexample | `paper_listing34_non_convergent` | `[propext]` |

### Mechanized 3-Operation Counterexample to Paper Listing 3.4
Consider 3 causally valid operations starting from an empty document (`origin = none` = start delimiter, `rightRef = none` = end delimiter):
- $a$: creator `2`, seq `1`, `origin = start`, `right = end`, content `"a"`
- $b$: creator `2`, seq `2`, `origin = a`, `right = end`, content `"b"` (inserted right after $a$)
- $c$: creator `1`, seq `1`, `origin = start`, `right = end`, content `"c"` (concurrent with $a, b$)

Under literal Listing 3.4 (`paperListing34Insert`):
- **Order 1 (`[a, b, c]`)**: When inserting $c$ into `[a, b]`:
  - At $o = a$: `o.origin == c.origin (-1)` and `a.creator (2) < c.creator (1)` is **false**, so `insertPos` stays `0`, and `else if i.origin > o.origin` (`-1 > -1`) is **false**, so the loop continues!
  - At $o = b$: `c.origin (-1) <= b.origin (0)` is **true** and `b.origin != c.origin` is **true**, so Listing 3.4 erroneously sets `insertPos := 2` → produces **`"abc"`** (`paper_listing34_order1`).
- **Order 2 (`[c, a, b]`)**: $a$ integrates after $c$ (`1 < 2`), then $b$ integrates after $a$ → produces **`"cab"`** (`paper_listing34_order2`).
- Thus `order1 ≠ order2` (`paper_listing34_non_convergent`).

---

## 3. Bridging `collabnote`'s `CRDT.integrate` to `LeanYjs` (`CollabNoteFV.YjsBaseline`)

In [YjsBaseline.lean](../verification/CollabNoteFV/YjsBaseline.lean), we formalized `collabnote`'s exact [CRDT.java](../shared/src/main/java/com/collabnote/crdt/CRDT.java#L306-L370) integration scan (`collabnoteDestIdx`), `findPosition` ([CRDT.java](../shared/src/main/java/com/collabnote/crdt/CRDT.java#L116-L138)), and `setDeleted`, and proved:

| Theorem in [YjsBaseline.lean](../verification/CollabNoteFV/YjsBaseline.lean) | Guarantee | Axioms |
|---|---|---|
| `collabnote_eq_leanYjs_universal` | For **all** documents, items, and valid intervals `-1 ≤ leftIdx`, `collabnote`'s `CRDT.integrate` scan computes the **exact same destination index** as `LeanYjs.findIntegratedIndex` | `[propext, Quot.sound]` |
| `collabnote_intention_preservation` | `(leftIdx + 1).toNat ≤ destIdx ≤ rightIdx` — every item integrates strictly between `originLeft` and `originRight` (Paper Sec. 3.2) | `[propext, Quot.sound]` |
| `yjs_resolves_paper_listing34_bug` | Converges to `"cab"` on all 3 causal orders of `{a, b, c}` | `[]` |
| `deleteById_idempotent`, `deleteById_commutative` | Tombstone deletion is idempotent and commutative | `[]` |
| `findPosition_left_never_deleted` | Paper Sec. 3.5 Fig. 4 invariant: `localInsert` never selects a deleted item as `originLeft` | `[propext, Quot.sound]` |

### How to Re-Run the Lean 4 Verification
```bash
cd verification
lake build
```
Build completes in ~2 seconds with **7 jobs, 0 errors, 0 warnings, 0 `sorry`s**.
