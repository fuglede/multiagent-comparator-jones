import Proofs.ThirteenCrossingHintedProfiles.Profile32233Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds32233_0 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 2, 1]]

def seeds32233_1 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 1, 2]]

theorem seeds32233_exact : maximalRunSeeds [3, 2, 2, 3, 3] 3 = seeds32233_0 ++ seeds32233_1 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
