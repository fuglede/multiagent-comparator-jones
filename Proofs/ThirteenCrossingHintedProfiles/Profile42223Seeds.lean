import Proofs.ThirteenCrossingHintedProfiles.Profile42223Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds42223_0 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 0, 2, 1]]

def seeds42223_1 : List (List Nat) :=
  [[0, 0, 1, 0, 0, 2, 1, 2]]

def seeds42223_2 : List (List Nat) :=
  [[0, 0, 0, 2, 1, 0, 2, 1]]

def seeds42223_3 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 2, 1, 2]]

theorem seeds42223_exact : maximalRunSeeds [4, 2, 2, 2, 3] 3 = seeds42223_0 ++ seeds42223_1 ++ seeds42223_2 ++ seeds42223_3 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
