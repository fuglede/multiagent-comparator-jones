import Proofs.ThirteenCrossingOrderCover

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def rows42223_0 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 4, 4, 3, 2, 1, 4, 3, 2], [⟨6,0,0,2,7⟩,⟨9,1,1,7,5⟩]),
   ([0, 0, 0, 1, 0, 4, 3, 2, 1, 4, 4, 3, 2], [⟨0,5,5,7,0⟩,⟨10,0,0,6,4⟩])]

def rows42223_1 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 4, 3, 2, 1, 4, 3, 2, 4], [⟨0,5,5,7,0⟩,⟨8,1,1,2,5⟩]),
   ([0, 0, 0, 1, 0, 3, 2, 1, 4, 4, 3, 2, 4], [⟨9,0,0,1,4⟩,⟨12,0,5,7,2⟩])]

def rows42223_2 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 4, 4], [⟨7,1,1,2,6⟩,⟨12,0,5,7,2⟩]),
   ([0, 0, 0, 1, 0, 2, 1, 4, 4, 3, 2, 4, 3], [⟨8,0,0,1,5⟩,⟨11,0,0,7,3⟩])]

def rows42223_3 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 4, 3], [⟨6,1,1,2,7⟩,⟨11,0,0,7,3⟩]),
   ([0, 0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 3, 4], [⟨6,1,1,2,7⟩,⟨10,0,0,0,3⟩])]

def rows42223_4 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 2, 1, 3, 2, 4, 4, 3, 4], [⟨10,0,0,0,3⟩]),
   ([0, 0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 4], [⟨9,0,0,0,4⟩])]

def rows42223 : List (List Nat × List LoweringHint) :=
  [rows42223_0, rows42223_1, rows42223_2, rows42223_3, rows42223_4].flatten

def orders42223 : List (List Nat) := rows42223.map Prod.fst

end Jones.ThirteenCrossing.HintedProfiles
