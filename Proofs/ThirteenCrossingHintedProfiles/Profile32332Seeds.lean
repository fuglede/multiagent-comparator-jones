import Proofs.ThirteenCrossingHintedProfiles.Profile32332Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds32332_0 : List (List Nat) :=
  [[0, 0, 2, 2, 1, 0, 2, 1]]

def seeds32332_1 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 2, 2, 1]]

def seeds32332_2 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 2, 1, 2]]

def seeds32332_3 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 2, 1, 2]]

def seeds32332_4 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 1, 2, 2]]

theorem seeds32332_exact : maximalRunSeeds [3, 2, 3, 3, 2] 3 = seeds32332_0 ++ seeds32332_1 ++ seeds32332_2 ++ seeds32332_3 ++ seeds32332_4 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
