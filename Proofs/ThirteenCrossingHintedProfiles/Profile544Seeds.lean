import Proofs.ThirteenCrossingHintedProfiles.Profile544Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds544_0 : List (List Nat) :=
  [[0, 0, 1, 1, 0, 1, 0, 0, 1],
   [0, 0, 1, 0, 1, 1, 0, 0, 1],
   [0, 0, 0, 1, 1, 1, 0, 0, 1],
   [0, 0, 1, 1, 0, 0, 1, 0, 1]]

def seeds544_1 : List (List Nat) :=
  [[0, 0, 1, 0, 1, 0, 1, 0, 1],
   [0, 0, 0, 1, 1, 0, 1, 0, 1],
   [0, 0, 1, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 1, 0, 1, 1, 0, 1]]

def seeds544_2 : List (List Nat) :=
  [[0, 0, 0, 0, 1, 1, 1, 0, 1],
   [0, 0, 1, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 1, 1, 0, 0, 1, 1],
   [0, 0, 1, 0, 0, 1, 0, 1, 1]]

def seeds544_3 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 1, 0, 1, 1],
   [0, 0, 0, 0, 1, 1, 0, 1, 1],
   [0, 0, 0, 1, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 1, 0, 1, 1, 1]]

theorem seeds544_exact : maximalRunSeeds [5, 4, 4] 2 = seeds544_0 ++ seeds544_1 ++ seeds544_2 ++ seeds544_3 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
