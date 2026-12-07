import Proofs.ThirteenCrossingHintedProfiles.Profile553Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds553_0 : List (List Nat) :=
  [[0, 0, 1, 1, 1, 0, 1, 0, 0, 1],
   [0, 0, 1, 1, 0, 1, 1, 0, 0, 1],
   [0, 0, 1, 0, 1, 1, 1, 0, 0, 1],
   [0, 0, 0, 1, 1, 1, 1, 0, 0, 1]]

def seeds553_1 : List (List Nat) :=
  [[0, 0, 1, 1, 1, 0, 0, 1, 0, 1],
   [0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
   [0, 0, 1, 1, 0, 1, 0, 1, 0, 1],
   [0, 0, 1, 0, 1, 1, 0, 1, 0, 1]]

def seeds553_2 : List (List Nat) :=
  [[0, 0, 0, 1, 1, 1, 0, 1, 0, 1],
   [0, 0, 1, 1, 0, 0, 1, 1, 0, 1],
   [0, 0, 1, 0, 1, 0, 1, 1, 0, 1],
   [0, 0, 0, 1, 1, 0, 1, 1, 0, 1]]

def seeds553_3 : List (List Nat) :=
  [[0, 0, 1, 0, 0, 1, 1, 1, 0, 1],
   [0, 0, 0, 1, 0, 1, 1, 1, 0, 1],
   [0, 0, 0, 0, 1, 1, 1, 1, 0, 1],
   [0, 0, 1, 1, 0, 1, 0, 0, 1, 1]]

def seeds553_4 : List (List Nat) :=
  [[0, 0, 1, 0, 1, 1, 0, 0, 1, 1],
   [0, 0, 0, 1, 1, 1, 0, 0, 1, 1],
   [0, 0, 1, 1, 0, 0, 1, 0, 1, 1],
   [0, 0, 1, 0, 1, 0, 1, 0, 1, 1]]

def seeds553_5 : List (List Nat) :=
  [[0, 0, 0, 1, 1, 0, 1, 0, 1, 1],
   [0, 0, 1, 0, 0, 1, 1, 0, 1, 1],
   [0, 0, 0, 1, 0, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 1, 1, 1, 0, 1, 1]]

def seeds553_6 : List (List Nat) :=
  [[0, 0, 1, 0, 1, 0, 0, 1, 1, 1],
   [0, 0, 0, 1, 1, 0, 0, 1, 1, 1],
   [0, 0, 1, 0, 0, 1, 0, 1, 1, 1],
   [0, 0, 0, 1, 0, 1, 0, 1, 1, 1]]

def seeds553_7 : List (List Nat) :=
  [[0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
   [0, 0, 0, 1, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 1, 0, 1, 1, 1, 1]]

theorem seeds553_exact : maximalRunSeeds [5, 5, 3] 2 = seeds553_0 ++ seeds553_1 ++ seeds553_2 ++ seeds553_3 ++ seeds553_4 ++ seeds553_5 ++ seeds553_6 ++ seeds553_7 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
