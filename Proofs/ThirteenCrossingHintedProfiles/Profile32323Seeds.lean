import Proofs.ThirteenCrossingHintedProfiles.Profile32323Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds32323_0 : List (List Nat) :=
  [[0, 0, 2, 2, 1, 0, 2, 1],
   [0, 0, 2, 1, 0, 2, 2, 1],
   [0, 0, 2, 1, 0, 2, 1, 2]]

def seeds32323_1 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 2, 1, 2]]

def seeds32323_2 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 1, 2, 2]]

theorem seeds32323_exact : maximalRunSeeds [3, 2, 3, 2, 3] 3 = seeds32323_0 ++ seeds32323_1 ++ seeds32323_2 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
