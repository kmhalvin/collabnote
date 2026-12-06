import CollabNoteFV.YjsBaseline

/-!
# Formal Specification of `collabnote`'s Centralized-Server GC Optimization

This module formalizes the data structures, bit-flag metadata, level hierarchy,
delete-group predicates, client-side GC + origin rewiring, server-side conflict
detection, and client-side recovery protocol implemented in:
- `shared/src/main/java/com/collabnote/crdt/gc/GCCRDTItem.java`
- `shared/src/main/java/com/collabnote/crdt/gc/GCCRDT.java`
- `server/src/main/java/com/collabnote/server/gc/GarbageCollectorManager.java`
-/

namespace CollabNoteFV.GC

open CollabNoteFV.YjsBaseline

/-! ## 1. `GCCRDTItem.java` Bit-Flag Representation (lines 14–68) -/

def getGcFlag (f : UInt8) : Bool := (f &&& 1) > 0
def getLevelBaseFlag (f : UInt8) : Bool := (f &&& 2) > 0
def getLeftRefFlag (f : UInt8) : UInt8 := (f &&& 12) / 4
def getRightRefFlag (f : UInt8) : UInt8 := (f &&& 48) / 16
def getServerGcFlag (f : UInt8) : Bool := (f &&& 64) > 0

/-- Exact transcription of `GCCRDTItem.increaseLeftRefrencer()` (lines 56–59). -/
def increaseLeftRefFlag (f : UInt8) : UInt8 :=
  if getLeftRefFlag f < 2 then
    f ^^^ (((f &&& 4) * 2) + 4)
  else
    f

/-- Exact transcription of `GCCRDTItem.increaseRightRefrencer()` (lines 65–68). -/
def increaseRightRefFlag (f : UInt8) : UInt8 :=
  if getRightRefFlag f < 2 then
    f ^^^ (((f &&& 16) * 2) + 16)
  else
    f

/-! ## 2. `GCCRDTItem` Structure & `setLevel` (lines 11–123) -/

/-- Full abstract state of a `GCCRDTItem`. -/
structure GCItem where
  id : CRDTId
  originLeft : Option CRDTId
  originRight : Option CRDTId
  isDeleted : Bool := false
  content : String := ""
  level : Nat := 0
  levelBase : Bool := false
  leftRef : Nat := 0
  rightRef : Nat := 0
  isGc : Bool := false
  serverGc : Bool := false
  deriving DecidableEq, Repr

/-- Erase GC metadata down to a base `CRDTItem`. -/
def GCItem.toBase (x : GCItem) : CRDTItem :=
  ⟨x.id, x.originLeft, x.originRight, x.isDeleted, x.content⟩

/-- Result of `GCCRDTItem.setLevel()` (`GCCRDTItem.java:83-101`):
    `(newLevel, markOriginLeftBase, markOriginRightBase)`. -/
def computeLevel (oL oR : Option Nat) : Nat × Bool × Bool :=
  match oL, oR with
  | none, _ => (0, false, false)
  | _, none => (0, false, false)
  | some lvL, some lvR =>
    if lvL == lvR then
      (lvL + 1, true, true)
    else if lvL > lvR then
      (lvL, false, true)
    else
      (lvR, true, false)

/-! ## 3. Delete-Group Predicates (`GCCRDTItem.java:103-123`) -/

/-- `GCCRDTItem.isGarbageCollectable()` (lines 103–109):
    deleted, left exists on same level and is deleted, right exists on same level. -/
def isGarbageCollectable (left? : Option GCItem) (cur : GCItem) (right? : Option GCItem) : Bool :=
  cur.isDeleted &&
  (match left? with
   | none => false
   | some l => cur.level == l.level && l.isDeleted) &&
  (match right? with
   | none => false
   | some r => cur.level == r.level)

/-- `GCCRDTItem.isDeleteGroupDelimiter()` (lines 111–116):
    left delimiter of a delete group — deleted, and left is null, different level, or not deleted. -/
def isDeleteGroupDelimiter (left? : Option GCItem) (cur : GCItem) : Bool :=
  cur.isDeleted &&
  (match left? with
   | none => true
   | some l => cur.level != l.level || !l.isDeleted)

/-- `GCCRDTItem.isRightDeleteGroupDelimiter()` (lines 118–123):
    right delimiter of a delete group — left is same level & deleted, and cur is either
    not deleted or right is null / different level. -/
def isRightDeleteGroupDelimiter (left? : Option GCItem) (cur : GCItem) (right? : Option GCItem) : Bool :=
  (match left? with
   | none => false
   | some l => cur.level == l.level && l.isDeleted) &&
  (!cur.isDeleted ||
   (match right? with
    | none => true
    | some r => cur.level != r.level))

/-! ## 4. Physical GC Eligibility & Origin Rewiring (`GCCRDT.java:71-162`) -/

/-- Exact eligibility check in `GCCRDT.java:124` (current implementation):
    `!o.getLevelBase() && o.getLeftRefrencer() < 2 && o.getRightRefrencer() < 2`. -/
def isPhysicallyRemovable (o : GCItem) : Bool :=
  !o.levelBase && o.leftRef < 2 && o.rightRef < 2

/-- Strengthened eligibility check preventing external dangling `originRight` pointers
    (eliminating Bug H7): requires `leftRef = 0` instead of `leftRef < 2`. -/
def isSafelyRemovable (o : GCItem) : Bool :=
  !o.levelBase && o.leftRef == 0 && o.rightRef < 2

/-- Visible items projection on a `GCCRDT` document list. -/
def gcVisibleItems (doc : List GCItem) : List CRDTItem :=
  (doc.map GCItem.toBase).filter (fun x => !x.isDeleted)

/-- Visible text projection on a `GCCRDT` document list. -/
def gcVisibleText (doc : List GCItem) : String :=
  String.join (gcVisibleItems doc |>.map (fun x => x.content))

/-- Neighbor accessors in a list `doc` at index `idx`. -/
def leftOf (doc : List GCItem) (idx : Nat) : Option GCItem :=
  if idx == 0 then none else doc[idx - 1]?

def rightOf (doc : List GCItem) (idx : Nat) : Option GCItem :=
  doc[idx + 1]?

/-- Stability predicate for delete group `(leftIdx, rightIdx)` (`GCCRDT.java:92-100`):
    every interior item strictly between `leftIdx` and `rightIdx` is `isGarbageCollectable`. -/
def isDeleteGroupStable (doc : List GCItem) (leftIdx rightIdx : Nat) : Prop :=
  leftIdx < rightIdx ∧
  rightIdx < doc.length ∧
  ∀ k, leftIdx < k → k < rightIdx →
    match doc[k]? with
    | some cur => isGarbageCollectable (leftOf doc k) cur (rightOf doc k) = true
    | none => False

/-- Filter an interior slice of a stable delete group using predicate `removable`,
    retaining all non-removable items. -/
def filterInterior (removable : GCItem → Bool) (interior : List GCItem) : List GCItem :=
  interior.filter (fun o => !removable o)

/-- Rewire `originLeft` and `originRight` of unremovable items in `[L, kept..., R]`
    when their origins were removed (`GCCRDT.java:144-159`). -/
def rewireUnremovable (removedIds : List CRDTId) (group : List GCItem) : List GCItem :=
  let rec go (prev? : Option GCItem) : List GCItem → List GCItem
    | [] => []
    | cur :: rest =>
      let next? := rest.head?
      let newOL :=
        match cur.originLeft with
        | some oid =>
          if removedIds.contains oid then
            match prev? with
            | none => none
            | some p =>
              if p.originRight == some cur.id then p.originLeft else some p.id
          else cur.originLeft
        | none => none
      let newOR :=
        match cur.originRight with
        | some oid =>
          if removedIds.contains oid then next?.map (fun n => n.id)
          else cur.originRight
        | none => none
      let updated := { cur with originLeft := newOL, originRight := newOR }
      updated :: go (some updated) rest
  go none group

/-- Apply client-side GC to a single delete group slice `[prefix] ++ [L] ++ interior ++ [R] ++ [suffix]`. -/
def applyClientGCOnSplit (removable : GCItem → Bool)
    (pfx : List GCItem) (leftDelim : GCItem) (interior : List GCItem)
    (rightDelim : GCItem) (sfx : List GCItem) : List GCItem :=
  let removedIds := (interior.filter removable).map (fun o => o.id)
  let keptInterior := filterInterior removable interior
  let unremovable := leftDelim :: keptInterior ++ [rightDelim]
  let rewired := rewireUnremovable removedIds unremovable
  pfx ++ rewired ++ sfx

/-! ## 5. Idealized vs. Buggy Recovery (`GCCRDT.java:166-266`) -/

/-- Idealized lossless recovery of a delete group `[L, m₁..mₖ, R]`:
    replaces the client's compacted span `[L, kept..., R]` with the server's
    authoritative un-GC'd span `[L, m₁..mₖ, R]` (preserving `pfx` and `sfx`). -/
def applyIdealRecoverOnSplit
    (pfx : List GCItem) (serverGroup : List GCItem) (sfx : List GCItem) : List GCItem :=
  pfx ++ serverGroup ++ sfx

/-- Exact model of the off-by-one origin restoration loop in `GCCRDT.java:218-258`:
    `latestCounter += deleteGroup.gcItems.size() - 1` across multiple delete groups! -/
def buggyMultiGroupRecoverOrigins (groups : List (List GCItem)) (recovered : List GCItem) :
    List GCItem :=
  let rec goGroups (gs : List (List GCItem)) (latestCounter : Nat) (acc : List GCItem) : List GCItem :=
    match gs with
    | [] => acc
    | g :: rest =>
      let rec goItems (items : List GCItem) (i : Nat) (cur : List GCItem) : List GCItem :=
        match items with
        | [] => cur
        | src :: more =>
          let targetIdx := latestCounter + i
          let nextCur :=
            match cur[targetIdx]? with
            | none => cur
            | some tgt =>
              cur.set targetIdx { tgt with originLeft := src.originLeft, originRight := src.originRight }
          goItems more (i + 1) nextCur
      let acc' := goItems g 0 acc
      -- BUG from GCCRDT.java:257: subtracts 1 instead of advancing by g.length!
      goGroups rest (latestCounter + (g.length - 1)) acc'
  goGroups groups 0 recovered

/-! ## 6. Centralized Client-Server Protocol State Machine -/

/-- Broadcast message types emitted by the centralized server (`DataPayload.java`). -/
inductive ServerMsg where
  | insert (item : CRDTItem)
  | delete (targetId : CRDTId)
  | gc (leftId rightId : CRDTId)
  | recoverAndInsert (groupLeftId groupRightId : CRDTId) (serverSpan : List GCItem) (item : CRDTItem)
  deriving DecidableEq, Repr

/-- Simulation / Refinement relation between a GC-compacted client replica `clientDoc`
    and the authoritative un-GC'd server replica `serverDoc`.
    Intuitively: `clientDoc` is obtained from `serverDoc` by erasing some subset of
    deleted interior items (`removed`), possibly rewiring origins on surviving items
    inside `serverGc` groups, while preserving every visible item's identity, deletion
    flag, content, and exact relative order. -/
structure RefinesServer (clientDoc serverDoc : List GCItem) : Prop where
  /-- Every item in `clientDoc` is a surviving item from `serverDoc` in the exact same order,
      with identical `id`, `isDeleted`, and `content`. -/
  visible_eq : gcVisibleItems clientDoc = gcVisibleItems serverDoc
  /-- Every item omitted from `clientDoc` (present in `serverDoc` but not `clientDoc`)
      is deleted (a tombstone). -/
  omitted_are_deleted : ∀ s ∈ serverDoc,
    (∀ c ∈ clientDoc, c.id ≠ s.id) → s.isDeleted = true
  /-- Every item in `clientDoc` exists in `serverDoc` with the same `isDeleted` and `content`. -/
  client_sub_server : ∀ c ∈ clientDoc,
    ∃ s ∈ serverDoc, c.id = s.id ∧ c.isDeleted = s.isDeleted ∧ c.content = s.content

end CollabNoteFV.GC
