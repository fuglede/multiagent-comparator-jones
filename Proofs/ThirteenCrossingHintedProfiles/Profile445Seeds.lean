import Proofs.ThirteenCrossingHintedProfiles.Profile445Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds445_0 : List (List Nat) :=
  [[0, 0, 1, 1, 1, 0, 0, 1],
   [0, 1, 0, 1, 0, 1, 0, 1],
   [0, 0, 1, 1, 0, 1, 0, 1]]

def seeds445_1 : List (List Nat) :=
  [[0, 0, 1, 0, 1, 1, 0, 1],
   [0, 0, 0, 1, 1, 1, 0, 1]]

def seeds445_2 : List (List Nat) :=
  [[0, 0, 1, 1, 0, 0, 1, 1],
   [0, 0, 1, 0, 1, 0, 1, 1],
   [0, 0, 0, 1, 1, 0, 1, 1],
   [0, 0, 1, 0, 0, 1, 1, 1]]

def seeds445_3 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 1, 1, 1]]

theorem seeds445_exact : maximalRunSeeds [4, 4, 5] 2 = seeds445_0 ++ seeds445_1 ++ seeds445_2 ++ seeds445_3 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
