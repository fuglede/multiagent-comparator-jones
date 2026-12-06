import Proofs.ThirteenCrossingHintedProfiles.Profile22342Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds22342_0 : List (List Nat) :=
  [[0, 2, 2, 1, 0, 2, 1]]

def seeds22342_1 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 2, 1]]

def seeds22342_2 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 1, 2]]

def seeds22342_3 : List (List Nat) :=
  [[0, 1, 0, 2, 2, 1, 2]]

def seeds22342_4 : List (List Nat) :=
  [[0, 1, 0, 2, 1, 2, 2]]

theorem seeds22342_exact : maximalRunSeeds [2, 2, 3, 4, 2] 3 = seeds22342_0 ++ seeds22342_1 ++ seeds22342_2 ++ seeds22342_3 ++ seeds22342_4 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
