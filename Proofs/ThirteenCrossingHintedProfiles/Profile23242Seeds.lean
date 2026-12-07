import Proofs.ThirteenCrossingHintedProfiles.Profile23242Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds23242_0 : List (List Nat) :=
  [[0, 2, 1, 2, 1, 0, 1],
   [0, 2, 1, 1, 0, 2, 1],
   [0, 1, 2, 1, 0, 2, 1]]

def seeds23242_1 : List (List Nat) :=
  [[0, 1, 2, 1, 0, 1, 2],
   [0, 1, 1, 0, 2, 1, 2],
   [0, 2, 1, 0, 2, 1, 1]]

def seeds23242_2 : List (List Nat) :=
  [[0, 2, 1, 0, 1, 2, 1],
   [0, 1, 0, 2, 1, 2, 1],
   [0, 1, 0, 2, 1, 1, 2],
   [0, 1, 0, 1, 2, 1, 2]]

theorem seeds23242_exact : maximalRunSeeds [2, 3, 2, 4, 2] 3 = seeds23242_0 ++ seeds23242_1 ++ seeds23242_2 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
