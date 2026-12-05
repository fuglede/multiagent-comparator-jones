import Proofs.ThirteenCrossingHintedProfiles.Profile42322Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds42322_0 : List (List Nat) :=
  [[0, 0, 2, 2, 1, 0, 0, 2, 1],
   [0, 0, 2, 1, 0, 0, 2, 2, 1],
   [0, 0, 2, 1, 0, 0, 2, 1, 2],
   [0, 0, 1, 0, 0, 2, 2, 1, 2]]

def seeds42322_1 : List (List Nat) :=
  [[0, 0, 1, 0, 0, 2, 1, 2, 2],
   [0, 0, 0, 2, 2, 1, 0, 2, 1],
   [0, 0, 0, 2, 1, 0, 2, 2, 1],
   [0, 0, 0, 2, 1, 0, 2, 1, 2]]

def seeds42322_2 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 2, 2, 1, 2]]

def seeds42322_3 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 2, 1, 2, 2]]

theorem seeds42322_exact : maximalRunSeeds [4, 2, 3, 2, 2] 3 = seeds42322_0 ++ seeds42322_1 ++ seeds42322_2 ++ seeds42322_3 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
