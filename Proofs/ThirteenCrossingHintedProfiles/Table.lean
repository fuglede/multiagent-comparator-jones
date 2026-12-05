import Proofs.ThirteenCrossingProfileBatches
import Proofs.ThirteenCrossingHintedProfiles.Profile22252Rows
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Rows
import Proofs.ThirteenCrossingHintedProfiles.Profile25222Rows
import Proofs.ThirteenCrossingHintedProfiles.Profile634Rows
import Proofs.ThirteenCrossingHintedProfiles.Profile652Rows
import Proofs.ThirteenCrossingHintedProfiles.Profile733Rows
import Proofs.ThirteenCrossingHintedProfiles.Profile742Rows
import Proofs.ThirteenCrossingHintedProfiles.Profile445Rows
import Proofs.ThirteenCrossingHintedProfiles.Profile535Rows

/-! Lowering hints for the certified four- and six-strand profiles. -/

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def order526_0 : List Nat := [0, 0, 0, 0, 2, 1, 0, 2, 2, 2, 1, 2, 2]

def order526_1 : List Nat := [0, 0, 0, 0, 1, 0, 2, 2, 2, 1, 2, 2, 2]

def orders526 : List (List Nat) := [order526_0,order526_1]

def order436_0 : List Nat := [0, 0, 0, 2, 1, 2, 1, 0, 2, 2, 1, 2, 2]

def order436_1 : List Nat := [0, 0, 0, 2, 1, 0, 2, 2, 1, 2, 1, 2, 2]

def orders436 : List (List Nat) := [order436_0,order436_1]

def order724_0 : List Nat := [0, 0, 0, 0, 1, 0, 0, 0, 2, 2, 2, 1, 2]

def order724_1 : List Nat := [0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 1, 2, 2]

def order724_2 : List Nat := [0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 2]

def order724_3 : List Nat := [0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 2, 1, 2]

def order724_4 : List Nat := [0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 2, 2]

def order724_5 : List Nat := [0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 2, 2, 2]

def order724_6 : List Nat := [0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 1, 2]

def order724_7 : List Nat := [0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 2, 2]

def order724_8 : List Nat := [0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 2]

def orders724 : List (List Nat) :=
  [order724_0,order724_1,order724_2,order724_3,order724_4,order724_5,order724_6,order724_7,order724_8]

def order283_0 : List Nat := [0, 1, 0, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1]

def order283_1 : List Nat := [0, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1]

def order283_2 : List Nat := [0, 1, 0, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2]

def order283_3 : List Nat := [0, 1, 0, 2, 1, 1, 1, 1, 2, 1, 1, 1, 2]

def order283_4 : List Nat := [0, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2]

def order283_5 : List Nat := [0, 1, 0, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2]

def order283_6 : List Nat := [0, 1, 0, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2]

def order283_7 : List Nat := [0, 1, 0, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2]

def order283_8 : List Nat := [0, 1, 0, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2]

def batch283_0 : List (List Nat) := [order283_0,order283_1,order283_2]

def batch283_1 : List (List Nat) := [order283_3,order283_4,order283_5]

def batch283_2 : List (List Nat) := [order283_6,order283_7,order283_8]

def orders283 : List (List Nat) := batch283_0 ++ batch283_1 ++ batch283_2

def order625_0 : List Nat := [0, 0, 0, 1, 0, 0, 0, 2, 2, 1, 2, 2, 2]

def order625_1 : List Nat := [0, 0, 0, 0, 0, 2, 1, 0, 2, 2, 2, 1, 2]

def order625_2 : List Nat := [0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 2, 1, 2]

def order625_3 : List Nat := [0, 0, 0, 0, 0, 2, 2, 1, 0, 2, 1, 2, 2]

def order625_4 : List Nat := [0, 0, 0, 0, 0, 2, 1, 0, 2, 2, 1, 2, 2]

def order625_5 : List Nat := [0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 1, 2, 2]

def order625_6 : List Nat := [0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 2, 2, 2]

def order625_7 : List Nat := [0, 0, 0, 0, 0, 1, 0, 2, 2, 1, 2, 2, 2]

def order625_8 : List Nat := [0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 2, 2]

def orders625 : List (List Nat) :=
  [order625_0,order625_1,order625_2,order625_3,order625_4,order625_5,order625_6,order625_7,order625_8]

def order355_0 : List Nat := [0, 0, 1, 2, 1, 2, 1, 2, 1, 0, 2, 1, 2]

def order355_1 : List Nat := [0, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2]

def order355_2 : List Nat := [0, 0, 2, 1, 2, 1, 0, 2, 1, 1, 2, 1, 2]

def order355_3 : List Nat := [0, 0, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2]

def order355_4 : List Nat := [0, 0, 1, 2, 1, 0, 2, 1, 2, 1, 2, 1, 2]

def order355_5 : List Nat := [0, 0, 1, 0, 2, 2, 1, 1, 2, 2, 1, 1, 2]

def order355_6 : List Nat := [0, 0, 2, 1, 0, 2, 1, 2, 1, 1, 2, 1, 2]

def order355_7 : List Nat := [0, 0, 2, 1, 0, 2, 1, 1, 2, 1, 2, 1, 2]

def order355_8 : List Nat := [0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2]

def order355_9 : List Nat := [0, 0, 1, 0, 1, 2, 2, 1, 1, 2, 2, 1, 2]

def order355_10 : List Nat := [0, 0, 1, 0, 2, 2, 1, 1, 2, 1, 1, 2, 2]

def order355_11 : List Nat := [0, 0, 1, 0, 2, 1, 1, 2, 2, 1, 1, 2, 2]

def order292_0 : List Nat := [0, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 2, 1]

def order292_1 : List Nat := [0, 1, 1, 1, 1, 1, 2, 1, 0, 1, 2, 1, 1]

def order292_2 : List Nat := [0, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 1]

def order292_3 : List Nat := [0, 1, 1, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1]

def order292_4 : List Nat := [0, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 2, 1]

def order292_5 : List Nat := [0, 1, 1, 1, 2, 1, 0, 1, 1, 2, 1, 1, 1]

def order292_6 : List Nat := [0, 1, 1, 1, 2, 1, 0, 1, 1, 1, 2, 1, 1]

def order292_7 : List Nat := [0, 1, 1, 1, 0, 1, 1, 2, 1, 1, 1, 2, 1]

def order292_8 : List Nat := [0, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 1, 2]

def order292_9 : List Nat := [0, 1, 1, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2]

def order292_10 : List Nat := [0, 1, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1]

def order292_11 : List Nat := [0, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1]

def order292_12 : List Nat := [0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1]

def order292_13 : List Nat := [0, 1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1]

def order292_14 : List Nat := [0, 1, 0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1]

def order292_15 : List Nat := [0, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1]

def order292_16 : List Nat := [0, 1, 0, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2]

def order292_17 : List Nat := [0, 1, 0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2]

def order292_18 : List Nat := [0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2]

def order292_19 : List Nat := [0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2]

def batch355_0 : List (List Nat) := [order355_0,order355_1,order355_2]

def batch355_1 : List (List Nat) := [order355_3,order355_4,order355_5]

def batch355_2 : List (List Nat) := [order355_6,order355_7,order355_8]

def batch355_3 : List (List Nat) := [order355_9,order355_10,order355_11]

def orders355 : List (List Nat) := batch355_0 ++ batch355_1 ++ batch355_2 ++ batch355_3

def batch292_0 : List (List Nat) := [order292_0,order292_1,order292_2]

def batch292_1 : List (List Nat) := [order292_3,order292_4,order292_5]

def batch292_2 : List (List Nat) := [order292_6,order292_7,order292_8]

def batch292_3 : List (List Nat) := [order292_9,order292_10,order292_11]

def batch292_4 : List (List Nat) := [order292_12,order292_13,order292_14]

def batch292_5 : List (List Nat) := [order292_15,order292_16,order292_17]

def batch292_6 : List (List Nat) := [order292_18,order292_19]

def orders292 : List (List Nat) :=
  batch292_0 ++ batch292_1 ++ batch292_2 ++ batch292_3 ++ batch292_4 ++ batch292_5 ++ batch292_6

private def table : List (List Nat × List LoweringHint) :=
  [(order526_0,[⟨4,0,0,1,9⟩,⟨9,0,0,0,4⟩]),
   (order526_1,[]),
   (order436_0,[⟨3,0,0,0,10⟩,⟨5,0,0,1,8⟩,⟨9,0,0,0,4⟩]),
   (order436_1,[⟨3,0,0,1,10⟩,⟨7,0,0,0,6⟩]),
   (order724_0,[]),
   (order724_1,[⟨4,0,0,3,9⟩,⟨9,0,0,0,4⟩]),
   (order724_2,[]),
   (order724_3,[]),
   (order724_4,[]),
   (order724_5,[]),
   (order724_6,[⟨10,0,0,0,3⟩]),
   (order724_7,[⟨6,0,0,1,7⟩]),
   (order724_8,[⟨8,0,0,0,5⟩]),
   (order283_0,[⟨1,0,0,0,12⟩,⟨12,0,0,0,0⟩]),
   (order283_1,[⟨1,0,0,0,12⟩,⟨12,0,0,0,0⟩]),
   (order283_2,[⟨1,0,0,0,11⟩]),
   (order283_3,[]),
   (order283_4,[⟨1,0,0,0,11⟩]),
   (order283_5,[]),
   (order283_6,[⟨1,0,0,0,11⟩]),
   (order283_7,[⟨1,0,0,0,11⟩]),
   (order283_8,[]),
   (order625_0,[]),
   (order625_1,[]),
   (order625_2,[⟨10,0,0,0,3⟩]),
   (order625_3,[⟨6,0,0,1,7⟩,⟨9,0,0,0,4⟩]),
   (order625_4,[⟨5,0,0,1,8⟩]),
   (order625_5,[]),
   (order625_6,[⟨5,0,0,1,8⟩,⟨8,0,0,0,5⟩]),
   (order625_7,[]),
   (order625_8,[⟨7,0,0,0,6⟩]),
   (order355_0,[⟨3,0,0,0,10⟩,⟨5,0,0,0,8⟩,⟨7,0,0,1,6⟩,⟨10,0,0,0,3⟩]),
   (order355_1,[⟨3,0,0,0,10⟩,⟨5,0,0,1,8⟩,⟨8,0,0,0,5⟩,⟨10,0,0,0,3⟩]),
   (order355_2,[⟨2,0,0,0,11⟩,⟨4,0,0,1,9⟩,⟨10,0,0,0,3⟩]),
   (order355_3,[⟨2,0,0,0,11⟩,⟨5,0,0,0,8⟩,⟨8,0,0,0,5⟩,⟨10,0,0,0,3⟩]),
   (order355_4,[⟨3,0,0,1,10⟩,⟨6,0,0,0,7⟩,⟨8,0,0,0,5⟩,⟨10,0,0,0,3⟩]),
   (order355_5,[]),
   (order355_6,[⟨2,0,0,1,11⟩,⟨5,0,0,0,8⟩,⟨10,0,0,0,3⟩]),
   (order355_7,[⟨2,0,0,1,11⟩,⟨8,0,0,0,5⟩,⟨10,0,0,0,3⟩]),
   (order355_8,[⟨4,0,0,0,9⟩,⟨6,0,0,0,7⟩,⟨8,0,0,0,5⟩,⟨10,0,0,0,3⟩]),
   (order355_9,[⟨2,0,0,0,10⟩,⟨10,0,0,0,3⟩]),
   (order355_10,[]),
   (order355_11,[]),
   (order292_0,[⟨8,0,0,0,0⟩,⟨12,0,0,0,0⟩]),
   (order292_1,[⟨7,0,0,0,0⟩,⟨12,0,0,0,0⟩]),
   (order292_2,[⟨7,0,0,0,0⟩,⟨12,0,0,0,0⟩]),
   (order292_3,[⟨6,0,0,0,0⟩,⟨12,0,0,0,0⟩]),
   (order292_4,[⟨6,0,0,0,0⟩,⟨12,0,0,0,0⟩]),
   (order292_5,[⟨5,0,0,0,0⟩,⟨12,0,0,0,0⟩]),
   (order292_6,[⟨5,0,0,0,0⟩,⟨12,0,0,0,0⟩]),
   (order292_7,[⟨3,0,0,0,0⟩,⟨12,0,0,0,0⟩]),
   (order292_8,[⟨3,0,0,0,0⟩]),
   (order292_9,[⟨3,0,0,0,0⟩]),
   (order292_10,[⟨1,0,0,0,12⟩,⟨7,0,0,0,6⟩,⟨12,0,0,0,0⟩]),
   (order292_11,[⟨1,0,0,0,12⟩,⟨12,0,0,0,0⟩]),
   (order292_12,[⟨1,0,0,0,12⟩,⟨8,0,0,0,5⟩,⟨12,0,0,0,0⟩]),
   (order292_13,[⟨1,0,0,0,12⟩,⟨12,0,0,0,0⟩]),
   (order292_14,[⟨1,0,0,0,12⟩,⟨12,0,0,0,0⟩]),
   (order292_15,[⟨1,0,0,0,12⟩,⟨9,0,0,0,4⟩,⟨12,0,0,0,0⟩]),
   (order292_16,[⟨1,0,0,0,11⟩]),
   (order292_17,[⟨1,0,0,0,11⟩]),
   (order292_18,[⟨1,0,0,0,11⟩]),
   (order292_19,[⟨1,0,0,0,11⟩,⟨10,0,0,0,3⟩])] ++ rows445 ++ rows535 ++ rows733 ++ rows742 ++ rows634 ++ rows652

private theorem table_checked :
    table.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

private def sixStrandTable : List (List Nat × List LoweringHint) :=
  rows25222 ++ rows22252 ++ rows23242

private theorem sixStrandTable_checked :
    sixStrandTable.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

/-- Use the checked table when available and discover hints on other orders. -/
def profileLoweringHints (n : Nat) (r : List Nat) : List LoweringHint :=
  if n = 3 then (table.lookup r).getD (loweringHints (decodeIndices n r))
  else if n = 5 then (sixStrandTable.lookup r).getD (loweringHints (decodeIndices n r))
  else loweringHints (decodeIndices n r)

private theorem lookupHints_checked (n : Nat) (entries : List (List Nat × List LoweringHint))
    (checked : entries.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices n r))) = true)
    (r : List Nat) :
    ((entries.lookup r).getD (loweringHints (decodeIndices n r))).all
      (checkLoweringHint (decodeIndices n r)) = true := by
  cases found : entries.lookup r with
  | none => exact loweringHints_checked (decodeIndices n r)
  | some hints =>
    obtain ⟨before,_,split,_⟩ := List.lookup_eq_some_iff.mp found
    have listed : (r,hints) ∈ entries := split ▸ List.mem_append_right before List.mem_cons_self
    exact List.all_eq_true.mp checked (r,hints) listed

theorem profileLoweringHints_checked (n : Nat) (r : List Nat) :
    (profileLoweringHints n r).all (checkLoweringHint (decodeIndices n r)) = true := by
  unfold profileLoweringHints
  by_cases width : n = 3
  · subst n
    simpa only [ite_true] using lookupHints_checked 3 table table_checked r
  · by_cases wider : n = 5
    · subst n
      simpa only [width,ite_false,ite_true] using
        lookupHints_checked 5 sixStrandTable sixStrandTable_checked r
    · rw [ite_eq_right width,ite_eq_right wider]
      exact loweringHints_checked (decodeIndices n r)

theorem ordersCovered_of_emptyCandidates (orders : List (List Nat))
    (checked : (orders.all fun r => (signedCandidatesWithSlots 3 r (profileLoweringHints 3 r)).isEmpty) = true) :
    OrdersCoveredWithHints 3 orders (profileLoweringHints 3) := by
  intro r listed w eligible
  have empty := List.all_eq_true.mp checked r listed
  have member := mem_signedCandidatesWithSlots_of_mem eligible
  cases candidates : signedCandidatesWithSlots 3 r (profileLoweringHints 3 r) with
  | nil => simp [candidates] at member
  | cons _ _ => simp [candidates] at empty

end Jones.ThirteenCrossing.HintedProfiles
