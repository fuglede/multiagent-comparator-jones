import Proofs.ThirteenCrossingHintedProfiles.Profile43222Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds43222_0 : List (List Nat) :=
  [[0, 0, 2, 1, 2, 1, 0, 0, 1],
   [0, 0, 2, 1, 1, 0, 0, 2, 1],
   [0, 0, 1, 2, 1, 0, 0, 2, 1],
   [0, 0, 1, 2, 1, 0, 0, 1, 2],
   [0, 0, 1, 1, 0, 0, 2, 1, 2]]

def seeds43222_1 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 2, 1, 0, 1],
   [0, 0, 2, 1, 0, 1, 0, 2, 1],
   [0, 0, 1, 0, 2, 1, 0, 2, 1],
   [0, 0, 1, 0, 2, 1, 0, 1, 2],
   [0, 0, 1, 0, 1, 0, 2, 1, 2]]

def seeds43222_2 : List (List Nat) :=
  [[0, 0, 0, 2, 1, 2, 1, 0, 1],
   [0, 0, 0, 2, 1, 1, 0, 2, 1],
   [0, 0, 0, 1, 2, 1, 0, 2, 1],
   [0, 0, 0, 1, 2, 1, 0, 1, 2],
   [0, 0, 0, 1, 1, 0, 2, 1, 2]]

def seeds43222_3 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 0, 2, 1, 1],
   [0, 0, 2, 1, 0, 0, 1, 2, 1],
   [0, 0, 1, 0, 0, 2, 1, 2, 1],
   [0, 0, 1, 0, 0, 2, 1, 1, 2],
   [0, 0, 1, 0, 0, 1, 2, 1, 2]]

def seeds43222_4 : List (List Nat) :=
  [[0, 0, 0, 2, 1, 0, 2, 1, 1],
   [0, 0, 0, 2, 1, 0, 1, 2, 1],
   [0, 0, 0, 1, 0, 2, 1, 2, 1],
   [0, 0, 0, 1, 0, 2, 1, 1, 2],
   [0, 0, 0, 1, 0, 1, 2, 1, 2]]

theorem seeds43222_exact : maximalRunSeeds [4, 3, 2, 2, 2] 3 = seeds43222_0 ++ seeds43222_1 ++ seeds43222_2 ++ seeds43222_3 ++ seeds43222_4 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
