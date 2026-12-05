import Proofs.ThirteenCrossingHintedProfiles.Profile535Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds535_0 : List (List Nat) :=
  [[0, 0, 1, 0, 1, 0, 0, 1],
   [0, 0, 0, 1, 1, 0, 0, 1],
   [0, 0, 1, 0, 0, 1, 0, 1]]

def seeds535_1 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 1, 1, 0, 1]]

def seeds535_2 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 0, 1, 1]]

def seeds535_3 : List (List Nat) :=
  [[0, 0, 0, 0, 1, 0, 1, 1]]

theorem seeds535_exact : maximalRunSeeds [5, 3, 5] 2 = seeds535_0 ++ seeds535_1 ++ seeds535_2 ++ seeds535_3 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
