import Proofs.ThirteenCrossingHintedProfiles.Profile22432Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds22432_0 : List (List Nat) :=
  [[0, 2, 2, 2, 1, 0, 2, 1],
   [0, 2, 2, 1, 0, 2, 2, 1]]

def seeds22432_1 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 2, 2, 1],
   [0, 2, 2, 1, 0, 2, 1, 2]]

def seeds22432_2 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 2, 1, 2]]

def seeds22432_3 : List (List Nat) :=
  [[0, 1, 0, 2, 2, 2, 1, 2]]

def seeds22432_4 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 1, 2, 2]]

def seeds22432_5 : List (List Nat) :=
  [[0, 1, 0, 2, 2, 1, 2, 2]]

def seeds22432_6 : List (List Nat) :=
  [[0, 1, 0, 2, 1, 2, 2, 2]]

theorem seeds22432_exact : maximalRunSeeds [2, 2, 4, 3, 2] 3 = seeds22432_0 ++ seeds22432_1 ++ seeds22432_2 ++ seeds22432_3 ++ seeds22432_4 ++ seeds22432_5 ++ seeds22432_6 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
