import Proofs.ThirteenCrossingProfileBatches

/-! Lowering hints for the four-strand profiles `[5,2,6]`, `[4,3,6]`, and `[7,2,4]`. -/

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

def orders724 : List (List Nat) := [order724_0,order724_1,order724_2,order724_3,order724_4,order724_5,order724_6,order724_7,order724_8]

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
   (order724_8,[⟨8,0,0,0,5⟩])]

private theorem table_checked :
    table.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

/-- Use the checked table when available and discover hints on other orders. -/
def profileLoweringHints (n : Nat) (r : List Nat) : List LoweringHint :=
  if n = 3 then (table.lookup r).getD (loweringHints (decodeIndices n r))
  else loweringHints (decodeIndices n r)

theorem profileLoweringHints_checked (n : Nat) (r : List Nat) :
    (profileLoweringHints n r).all (checkLoweringHint (decodeIndices n r)) = true := by
  unfold profileLoweringHints
  by_cases width : n = 3
  · subst n
    simp only [ite_true]
    cases found : table.lookup r with
    | none => exact loweringHints_checked (decodeIndices 3 r)
    | some hints =>
      obtain ⟨before,after,split,_⟩ := List.lookup_eq_some_iff.mp found
      have listed : (r,hints) ∈ table := split ▸ List.mem_append_right _ List.mem_cons_self
      exact List.all_eq_true.mp table_checked (r,hints) listed
  · rw [ite_eq_right width]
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
