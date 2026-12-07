import Proofs.ThirteenCrossingHintedProfiles.Profile42232Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds42232_0 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 0, 2, 1],
   [0, 0, 1, 0, 0, 2, 1, 2],
   [0, 0, 0, 2, 1, 0, 2, 1]]

def seeds42232_1 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 2, 1, 2]]

theorem seeds42232_exact : maximalRunSeeds [4, 2, 2, 3, 2] 3 = seeds42232_0 ++ seeds42232_1 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
