import Proofs.ThirteenCrossingHintedProfiles.Profile373Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds373_0 : List (List Nat) :=
  [[0, 1, 1, 1, 1, 1, 0, 1, 0, 1],
   [0, 1, 1, 1, 1, 0, 1, 1, 0, 1],
   [0, 1, 1, 1, 0, 1, 1, 1, 0, 1]]

def seeds373_1 : List (List Nat) :=
  [[0, 1, 1, 0, 1, 1, 1, 1, 0, 1],
   [0, 1, 0, 1, 1, 1, 1, 1, 0, 1],
   [0, 0, 1, 1, 1, 1, 1, 1, 0, 1]]

def seeds373_2 : List (List Nat) :=
  [[0, 1, 1, 1, 1, 0, 1, 0, 1, 1],
   [0, 1, 1, 1, 0, 1, 1, 0, 1, 1],
   [0, 1, 1, 0, 1, 1, 1, 0, 1, 1]]

def seeds373_3 : List (List Nat) :=
  [[0, 1, 0, 1, 1, 1, 1, 0, 1, 1],
   [0, 0, 1, 1, 1, 1, 1, 0, 1, 1],
   [0, 1, 1, 1, 0, 1, 0, 1, 1, 1]]

def seeds373_4 : List (List Nat) :=
  [[0, 1, 1, 0, 1, 1, 0, 1, 1, 1],
   [0, 1, 0, 1, 1, 1, 0, 1, 1, 1],
   [0, 0, 1, 1, 1, 1, 0, 1, 1, 1]]

def seeds373_5 : List (List Nat) :=
  [[0, 1, 1, 0, 1, 0, 1, 1, 1, 1],
   [0, 1, 0, 1, 1, 0, 1, 1, 1, 1],
   [0, 0, 1, 1, 1, 0, 1, 1, 1, 1]]

def seeds373_6 : List (List Nat) :=
  [[0, 1, 0, 1, 0, 1, 1, 1, 1, 1],
   [0, 0, 1, 1, 0, 1, 1, 1, 1, 1],
   [0, 0, 1, 0, 1, 1, 1, 1, 1, 1]]

theorem seeds373_exact : maximalRunSeeds [3, 7, 3] 2 = seeds373_0 ++ seeds373_1 ++ seeds373_2 ++ seeds373_3 ++ seeds373_4 ++ seeds373_5 ++ seeds373_6 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
