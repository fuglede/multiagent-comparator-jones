import Proofs.ThirteenCrossingHintedProfiles.Profile33223Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds33223_0 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 1, 0, 1],
   [0, 2, 1, 0, 1, 0, 2, 1],
   [0, 1, 0, 2, 1, 0, 2, 1]]

def seeds33223_1 : List (List Nat) :=
  [[0, 1, 0, 2, 1, 0, 1, 2],
   [0, 1, 0, 1, 0, 2, 1, 2],
   [0, 0, 2, 1, 2, 1, 0, 1]]

def seeds33223_2 : List (List Nat) :=
  [[0, 0, 2, 1, 1, 0, 2, 1],
   [0, 0, 1, 2, 1, 0, 2, 1],
   [0, 0, 1, 2, 1, 0, 1, 2]]

def seeds33223_3 : List (List Nat) :=
  [[0, 0, 1, 1, 0, 2, 1, 2],
   [0, 0, 2, 1, 0, 2, 1, 1],
   [0, 0, 2, 1, 0, 1, 2, 1]]

def seeds33223_4 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 1, 2, 1],
   [0, 0, 1, 0, 2, 1, 1, 2],
   [0, 0, 1, 0, 1, 2, 1, 2]]

theorem seeds33223_exact : maximalRunSeeds [3, 3, 2, 2, 3] 3 = seeds33223_0 ++ seeds33223_1 ++ seeds33223_2 ++ seeds33223_3 ++ seeds33223_4 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
