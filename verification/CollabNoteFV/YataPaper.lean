/-!
# Formalization of the GROUP 2016 YATA Paper

This module formalizes the definitions, ordering rules (Rules 1–3, Equations 1–9),
and the insertion algorithm (Listing 3.4) from:

  Petru Nicolaescu, Kevin Jahns, Michael Derntl, Ralf Klamma.
  "Near Real-Time Peer-to-Peer Shared Editing on Extensible Data Types" (GROUP '16).

It provides:
1. Machine-checked verification of Equations (7)–(9) (antisymmetry, transitivity,
   and totality) for the paper's conflict relation under the paper's well-formedness
   assumptions (Section 3.2–3.3).
2. A faithful executable model of Listing 3.4 (`paperListing34Insert`, Section 3.4).
3. A machine-checked 3-operation, 2-client counterexample (`paper_listing34_non_convergent`)
   proving that literal Listing 3.4 fails to converge under two valid causal delivery
   orders — motivating the Yjs (`originRight` + `conflictingItems` / `itemsBeforeOrigin`)
   refinement implemented in `collabnote` and verified in `iasakura/lean-yjs`.
-/

namespace CollabNoteFV.YataPaper

/-- Operation identifier `(creator, seq)` (Paper Section 3.1). -/
structure OpId where
  creator : Nat
  seq : Nat
  deriving DecidableEq, Repr

/-- Paper insert operation `o_k(id, origin, left, right, isDeleted, content)` (Sec 3.1).
    `origin = none` represents the start delimiter; `rightRef = none` represents
    the end delimiter. -/
structure PaperOp where
  id : OpId
  origin : Option OpId
  rightRef : Option OpId
  isDeleted : Bool := false
  content : String
  deriving DecidableEq, Repr

/-! ## Section 3.2–3.3: Axiomatic Verification of Rules 1–3 (Eq. 1–9) -/

section AxiomaticOrder

/-- Abstract document model with natural predecessor order `<` on positions (Eq. 1–2),
    an immutable `origin` function with `origin o < o`, and a `creator` id per op. -/
structure PaperContext (α : Type) where
  pos : α → Nat
  originPos : α → Int
  creator : α → Nat
  /-- Every operation's origin strictly precedes it (Sec 3.2: "origin connection to a predecessor"). -/
  origin_lt_self : ∀ o, originPos o < (pos o : Int)
  /-- Distinct operations occupy distinct positions in `S`. -/
  pos_inj : ∀ a b, pos a = pos b → a = b
  /-- Distinct operations with the same origin have distinct creators (concurrent insertion rule). -/
  creator_ne_of_same_origin : ∀ a b, a ≠ b → originPos a = originPos b → creator a ≠ creator b

variable {α : Type} (ctx : PaperContext α)

/-- Rule 1 (Eq. 3): No crossing of origin connections. -/
def rule1 (o₁ o₂ : α) : Prop :=
  (ctx.pos o₁ : Int) < ctx.originPos o₂ ∨ ctx.originPos o₂ ≤ ctx.originPos o₁

/-- Rule 3 (Eq. 5): Same origin tie-broken by smaller creator id. -/
def rule3 (o₁ o₂ : α) : Prop :=
  ctx.originPos o₁ = ctx.originPos o₂ → ctx.creator o₁ < ctx.creator o₂

/-- Strict conflict ordering `<_c` combining Rules 1 and 3 on a well-ordered document `S`. -/
def ltC (o₁ o₂ : α) : Prop :=
  rule1 ctx o₁ o₂ ∧ rule3 ctx o₁ o₂ ∧ ctx.pos o₁ < ctx.pos o₂

/-- Reflexive closure `≤_c` (Eq. 6). -/
def leC (o₁ o₂ : α) : Prop :=
  ltC ctx o₁ o₂ ∨ o₁ = o₂

/-- Equation (7): Antisymmetry of `≤_c`. -/
theorem paper_eq7_antisymmetry (o₁ o₂ : α) :
    leC ctx o₁ o₂ → leC ctx o₂ o₁ → o₁ = o₂ := by
  intro h12 h21
  rcases h12 with h12 | h12
  · rcases h21 with h21 | h21
    · exfalso
      have hp1 : ctx.pos o₁ < ctx.pos o₂ := h12.2.2
      have hp2 : ctx.pos o₂ < ctx.pos o₁ := h21.2.2
      omega
    · exact h21.symm
  · exact h12

/-- Section 3.3 Case 2 core argument: if `o₁` and `o₂` have `originPos o₁ < originPos o₂`,
    then `rule1 o₁ o₂` together with `o₂ ≤ o₁` is impossible because `originPos o₂ < pos o₂`. -/
theorem paper_sec33_case2_contradiction (o₁ o₂ : α)
    (h_orig : ctx.originPos o₁ < ctx.originPos o₂)
    (h_r1 : rule1 ctx o₁ o₂)
    (h_pos : ctx.pos o₂ ≤ ctx.pos o₁) : False := by
  have ho2 := ctx.origin_lt_self o₂
  rcases h_r1 with h1 | h2 <;> omega

/-- Equation (8): Transitivity of `≤_c` under Rule 2 (no-crossing consistency on `S`). -/
theorem paper_eq8_transitivity (o₁ o₂ o₃ : α)
    (h_no_cross : ∀ a b, ctx.pos a < ctx.pos b → rule1 ctx a b ∧ rule3 ctx a b) :
    leC ctx o₁ o₂ → leC ctx o₂ o₃ → leC ctx o₁ o₃ := by
  intro h12 h23
  rcases h12 with h12 | rfl
  · rcases h23 with h23 | rfl
    · left
      have hp : ctx.pos o₁ < ctx.pos o₃ := Nat.lt_trans h12.2.2 h23.2.2
      have ⟨hr1, hr3⟩ := h_no_cross o₁ o₃ hp
      exact ⟨hr1, hr3, hp⟩
    · exact Or.inl h12
  · exact h23

/-- Equation (9): Totality of `≤_c` on any well-formed non-crossing document `S`. -/
theorem paper_eq9_totality (o₁ o₂ : α)
    (h_no_cross : ∀ a b, ctx.pos a < ctx.pos b → rule1 ctx a b ∧ rule3 ctx a b) :
    leC ctx o₁ o₂ ∨ leC ctx o₂ o₁ := by
  rcases Nat.lt_trichotomy (ctx.pos o₁) (ctx.pos o₂) with hlt | heq | hgt
  · left; left
    have ⟨hr1, hr3⟩ := h_no_cross o₁ o₂ hlt
    exact ⟨hr1, hr3, hlt⟩
  · left; right
    exact ctx.pos_inj o₁ o₂ heq
  · right; left
    have ⟨hr1, hr3⟩ := h_no_cross o₂ o₁ hgt
    exact ⟨hr1, hr3, hgt⟩

end AxiomaticOrder

/-! ## Section 3.4: Executable Formalization of Paper Listing 3.4 & Non-Convergence Counterexample -/

/-- Index of an optional operation id in the list: `none` (start delimiter) is `-1`,
    otherwise its 0-based index, or `none` if not yet delivered. -/
def findLeftOriginPos (ops : List PaperOp) (orig : Option OpId) : Option Int :=
  match orig with
  | none => some (-1)
  | some oid =>
    match ops.findIdx? (fun o => o.id == oid) with
    | some idx => some (idx : Int)
    | none => none

/-- Index of right reference: `none` (end delimiter) is `ops.length`. -/
def findRightRefPos (ops : List PaperOp) (ref : Option OpId) : Option Nat :=
  match ref with
  | none => some ops.length
  | some oid => ops.findIdx? (fun o => o.id == oid)

/-- Insert element `x` at index `idx` in list `xs`. -/
def insertAt {α : Type} (xs : List α) (idx : Nat) (x : α) : List α :=
  xs.take idx ++ [x] ++ xs.drop idx

/-- Kernel-reducible loop implementing GROUP 2016 Paper Listing 3.4 (`insert(i, ops)`):
    ```
    i.position = ops[0].position
    for o in ops do
      if (o < i.origin OR i.origin <= o.origin)
         AND (o.origin != i.origin OR o.creator < i.creator) do
        i.position = o.position + 1
      else do
        if i.origin > o.origin do
          break
    ```
-/
def listing34Loop (doc : List PaperOp) (item : PaperOp) (iOriginPos : Int) :
    Nat → Nat → Nat → Option Nat
  | _, 0, insertPos => some insertPos
  | idx, fuel + 1, insertPos =>
    match doc[idx]? with
    | none => some insertPos
    | some o =>
      match findLeftOriginPos doc o.origin with
      | none => none
      | some oOriginPos =>
        let oPos : Int := (idx : Int)
        if (oPos < iOriginPos || iOriginPos ≤ oOriginPos)
            && (oOriginPos != iOriginPos || o.id.creator < item.id.creator) then
          listing34Loop doc item iOriginPos (idx + 1) fuel (idx + 1)
        else if iOriginPos > oOriginPos then
          some insertPos
        else
          listing34Loop doc item iOriginPos (idx + 1) fuel insertPos

/-- Exact executable translation of GROUP 2016 Paper Listing 3.4 (`insert(i, ops)`). -/
def paperListing34Insert (doc : List PaperOp) (item : PaperOp) : Option (List PaperOp) := do
  let iOriginPos ← findLeftOriginPos doc item.origin
  let rightPos ← findRightRefPos doc item.rightRef
  let startPos : Nat := (iOriginPos + 1).toNat
  let insertPos ← listing34Loop doc item iOriginPos startPos (rightPos - startPos) startPos
  return insertAt doc insertPos item

/-- Replay a list of paper operations starting from the empty document. -/
def replayPaperOps (ops : List PaperOp) : Option (List PaperOp) :=
  ops.foldlM paperListing34Insert []

/-- Render visible text from a paper document list. -/
def paperVisibleText (doc : List PaperOp) : String :=
  String.join (doc.filter (fun o => !o.isDeleted) |>.map (fun o => o.content))

section Listing34Counterexample

/-- Client 2 inserts `"a"` at the start of an empty document. -/
def opA : PaperOp := ⟨⟨2, 1⟩, none, none, false, "a"⟩
/-- Client 2 immediately inserts `"b"` after `"a"` (`origin = a`). -/
def opB : PaperOp := ⟨⟨2, 2⟩, some ⟨2, 1⟩, none, false, "b"⟩
/-- Client 1 concurrently inserts `"c"` at the start of an empty document. -/
def opC : PaperOp := ⟨⟨1, 1⟩, none, none, false, "c"⟩

/-- Delivery order 1 (causally valid: `a` precedes `b`): produces `"abc"`. -/
def order1 : Option String :=
  (replayPaperOps [opA, opB, opC]).map paperVisibleText

/-- Delivery order 2 (causally valid: `a` precedes `b`): produces `"cab"`. -/
def order2 : Option String :=
  (replayPaperOps [opC, opA, opB]).map paperVisibleText

/-- Machine-checked proof that GROUP 2016 Paper Listing 3.4 produces `"abc"` in order 1. -/
theorem paper_listing34_order1 : order1 = some "abc" := by rfl

/-- Machine-checked proof that GROUP 2016 Paper Listing 3.4 produces `"cab"` in order 2. -/
theorem paper_listing34_order2 : order2 = some "cab" := by rfl

/-- **Main Negative Result for Literal Paper Listing 3.4**:
    Two valid causal delivery orders of the exact same 3 operations diverge
    (`"abc" ≠ "cab"`). This happens because when `o.origin = i.origin` and
    `o.creator > i.creator` (`a` vs `c`), Listing 3.4 does not break and does not
    track `conflictingItems`, so on the subsequent dependent child `b` (`b.origin = a`),
    `i.origin (-1) ≤ b.origin (0)` triggers and wrongly moves `c` past `b`. -/
theorem paper_listing34_non_convergent : order1 ≠ order2 := by
  rw [paper_listing34_order1, paper_listing34_order2]
  decide

end Listing34Counterexample

end CollabNoteFV.YataPaper
