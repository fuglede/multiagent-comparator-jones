import Proofs.ThirteenCrossingHintedProfiles.Profile32242Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds32242_0 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 2, 1]]

def seeds32242_1 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 1, 2]]

theorem seeds32242_exact : maximalRunSeeds [3, 2, 2, 4, 2] 3 = seeds32242_0 ++ seeds32242_1 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
