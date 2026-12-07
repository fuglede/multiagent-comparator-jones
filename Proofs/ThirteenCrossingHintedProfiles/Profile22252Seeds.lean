import Proofs.ThirteenCrossingHintedProfiles.Profile22252Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds22252_0 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 1]]

def seeds22252_1 : List (List Nat) :=
  [[0, 1, 0, 2, 1, 2]]

theorem seeds22252_exact : maximalRunSeeds [2, 2, 2, 5, 2] 3 = seeds22252_0 ++ seeds22252_1 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
