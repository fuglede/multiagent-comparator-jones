import Proofs.ThirteenCrossingHintedProfiles.Profile463Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds463_0 : List (List Nat) :=
  [[0, 0, 1, 1, 1, 1, 1, 0, 0, 1],
   [0, 1, 1, 1, 0, 1, 0, 1, 0, 1],
   [0, 1, 1, 0, 1, 1, 0, 1, 0, 1],
   [0, 1, 0, 1, 1, 1, 0, 1, 0, 1]]

def seeds463_1 : List (List Nat) :=
  [[0, 0, 1, 1, 1, 1, 0, 1, 0, 1],
   [0, 1, 1, 0, 1, 0, 1, 1, 0, 1],
   [0, 1, 0, 1, 1, 0, 1, 1, 0, 1],
   [0, 0, 1, 1, 1, 0, 1, 1, 0, 1]]

def seeds463_2 : List (List Nat) :=
  [[0, 1, 0, 1, 0, 1, 1, 1, 0, 1],
   [0, 0, 1, 1, 0, 1, 1, 1, 0, 1],
   [0, 0, 1, 0, 1, 1, 1, 1, 0, 1],
   [0, 0, 0, 1, 1, 1, 1, 1, 0, 1]]

def seeds463_3 : List (List Nat) :=
  [[0, 0, 1, 1, 1, 1, 0, 0, 1, 1],
   [0, 1, 1, 0, 1, 0, 1, 0, 1, 1],
   [0, 1, 0, 1, 1, 0, 1, 0, 1, 1],
   [0, 0, 1, 1, 1, 0, 1, 0, 1, 1]]

def seeds463_4 : List (List Nat) :=
  [[0, 1, 0, 1, 0, 1, 1, 0, 1, 1],
   [0, 0, 1, 1, 0, 1, 1, 0, 1, 1],
   [0, 0, 1, 0, 1, 1, 1, 0, 1, 1],
   [0, 0, 0, 1, 1, 1, 1, 0, 1, 1]]

def seeds463_5 : List (List Nat) :=
  [[0, 0, 1, 1, 1, 0, 0, 1, 1, 1],
   [0, 1, 0, 1, 0, 1, 0, 1, 1, 1],
   [0, 0, 1, 1, 0, 1, 0, 1, 1, 1],
   [0, 0, 1, 0, 1, 1, 0, 1, 1, 1]]

def seeds463_6 : List (List Nat) :=
  [[0, 0, 0, 1, 1, 1, 0, 1, 1, 1],
   [0, 0, 1, 1, 0, 0, 1, 1, 1, 1],
   [0, 0, 1, 0, 1, 0, 1, 1, 1, 1],
   [0, 0, 0, 1, 1, 0, 1, 1, 1, 1]]

def seeds463_7 : List (List Nat) :=
  [[0, 0, 1, 0, 0, 1, 1, 1, 1, 1],
   [0, 0, 0, 1, 0, 1, 1, 1, 1, 1]]

theorem seeds463_exact : maximalRunSeeds [4, 6, 3] 2 = seeds463_0 ++ seeds463_1 ++ seeds463_2 ++ seeds463_3 ++ seeds463_4 ++ seeds463_5 ++ seeds463_6 ++ seeds463_7 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
