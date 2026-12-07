import Proofs.ThirteenCrossingHintedProfiles.Profile634Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds634_0 : List (List Nat) :=
  [[0, 0, 0, 1, 1, 0, 0, 0, 1],
   [0, 0, 1, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 1, 0, 1, 0, 0, 1]]

def seeds634_1 : List (List Nat) :=
  [[0, 0, 0, 0, 1, 1, 0, 0, 1],
   [0, 0, 0, 1, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 1, 0, 1, 0, 1]]

def seeds634_2 : List (List Nat) :=
  [[0, 0, 0, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 1, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 1, 1]]

theorem seeds634_exact : maximalRunSeeds [6, 3, 4] 2 = seeds634_0 ++ seeds634_1 ++ seeds634_2 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
