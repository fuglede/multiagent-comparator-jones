import Proofs.ThirteenCrossingHintedProfiles.Profile24232Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds24232_0 : List (List Nat) :=
  [[0, 2, 1, 2, 1, 1, 0, 1],
   [0, 2, 1, 1, 2, 1, 0, 1],
   [0, 1, 2, 1, 2, 1, 0, 1],
   [0, 2, 1, 1, 1, 0, 2, 1],
   [0, 1, 2, 1, 1, 0, 2, 1],
   [0, 1, 1, 2, 1, 0, 2, 1],
   [0, 1, 2, 1, 1, 0, 1, 2],
   [0, 1, 1, 2, 1, 0, 1, 2]]

def seeds24232_1 : List (List Nat) :=
  [[0, 1, 1, 1, 0, 2, 1, 2],
   [0, 2, 1, 2, 1, 0, 1, 1],
   [0, 2, 1, 1, 0, 2, 1, 1],
   [0, 1, 2, 1, 0, 2, 1, 1],
   [0, 2, 1, 1, 0, 1, 2, 1],
   [0, 1, 2, 1, 0, 1, 2, 1],
   [0, 1, 1, 0, 2, 1, 2, 1],
   [0, 1, 2, 1, 0, 1, 1, 2]]

def seeds24232_2 : List (List Nat) :=
  [[0, 1, 1, 0, 2, 1, 1, 2],
   [0, 1, 1, 0, 1, 2, 1, 2],
   [0, 2, 1, 0, 2, 1, 1, 1],
   [0, 2, 1, 0, 1, 2, 1, 1],
   [0, 1, 0, 2, 1, 2, 1, 1],
   [0, 2, 1, 0, 1, 1, 2, 1],
   [0, 1, 0, 2, 1, 1, 2, 1]]

def seeds24232_3 : List (List Nat) :=
  [[0, 1, 0, 1, 2, 1, 2, 1]]

def seeds24232_4 : List (List Nat) :=
  [[0, 1, 0, 2, 1, 1, 1, 2]]

def seeds24232_5 : List (List Nat) :=
  [[0, 1, 0, 1, 2, 1, 1, 2]]

def seeds24232_6 : List (List Nat) :=
  [[0, 1, 0, 1, 1, 2, 1, 2]]

theorem seeds24232_exact : maximalRunSeeds [2, 4, 2, 3, 2] 3 = seeds24232_0 ++ seeds24232_1 ++ seeds24232_2 ++ seeds24232_3 ++ seeds24232_4 ++ seeds24232_5 ++ seeds24232_6 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
