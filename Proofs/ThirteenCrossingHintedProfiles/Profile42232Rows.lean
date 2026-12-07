import Proofs.ThirteenCrossingOrderCover

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def rows42232_0 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 4, 3, 4, 3, 2, 1, 3, 2], [⟨0,5,5,5,0⟩,⟨8,0,0,1,5⟩]),
   ([0, 0, 0, 1, 0, 3, 4, 3, 2, 1, 4, 3, 2], [⟨0,5,5,5,1⟩,⟨6,0,0,2,7⟩])]

def rows42232_1 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 3, 4, 3, 2, 1, 3, 2, 4], [⟨0,5,5,5,1⟩,⟨7,0,0,1,6⟩,⟨12,0,5,5,2⟩]),
   ([0, 0, 0, 1, 0, 4, 3, 2, 1, 3, 4, 3, 2], [⟨6,0,0,1,7⟩,⟨10,0,0,6,4⟩])]

def rows42232_2 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 3, 2, 1, 4, 3, 4, 3, 2], [⟨7,1,1,1,6⟩,⟨11,0,0,5,3⟩]),
   ([0, 0, 0, 1, 0, 3, 2, 1, 3, 4, 3, 2, 4], [⟨4,1,1,2,8⟩,⟨9,0,0,1,4⟩])]

def rows42232_3 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 3, 4], [⟨9,0,0,0,4⟩,⟨11,0,0,5,2⟩,⟨12,0,5,7,2⟩]),
   ([0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 4, 3, 4], [⟨4,1,1,2,8⟩,⟨10,0,0,0,3⟩,⟨11,0,0,5,2⟩])]

def rows42232_4 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 2, 1, 4, 3, 4, 3, 2, 3], [⟨6,1,1,1,7⟩,⟨10,0,0,0,3⟩]),
   ([0, 0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 4, 3], [⟨8,0,0,1,5⟩])]

def rows42232_5 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 3, 4], [⟨9,0,0,0,4⟩]),
   ([0, 0, 0, 1, 0, 2, 1, 4, 3, 2, 3, 4, 3], [⟨8,0,0,0,5⟩,⟨11,0,0,7,3⟩])]

def rows42232_6 : List (List Nat × List LoweringHint) :=
  [([0, 0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 3], [⟨9,0,0,0,4⟩]),
   ([0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 4], [⟨7,0,0,0,5⟩,⟨10,0,0,0,3⟩])]

def rows42232 : List (List Nat × List LoweringHint) :=
  [rows42232_0, rows42232_1, rows42232_2, rows42232_3, rows42232_4, rows42232_5, rows42232_6].flatten

def orders42232 : List (List Nat) := rows42232.map Prod.fst

end Jones.ThirteenCrossing.HintedProfiles
