import Proofs.ThirteenCrossingHintedProfiles.Profile643Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds643_0 : List (List Nat) :=
  [[0, 0, 0, 1, 1, 1, 0, 0, 0, 1],
   [0, 0, 1, 1, 0, 0, 1, 0, 0, 1],
   [0, 0, 1, 0, 1, 0, 1, 0, 0, 1],
   [0, 0, 0, 1, 1, 0, 1, 0, 0, 1],
   [0, 0, 1, 0, 0, 1, 1, 0, 0, 1]]

def seeds643_1 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 1, 1, 0, 0, 1],
   [0, 0, 0, 0, 1, 1, 1, 0, 0, 1],
   [0, 0, 1, 0, 1, 0, 0, 1, 0, 1],
   [0, 0, 0, 1, 1, 0, 0, 1, 0, 1],
   [0, 0, 1, 0, 0, 1, 0, 1, 0, 1]]

def seeds643_2 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 1, 1, 0, 1, 0, 1],
   [0, 0, 0, 1, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 1, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 1, 1, 1, 0, 1]]

def seeds643_3 : List (List Nat) :=
  [[0, 0, 0, 1, 1, 0, 0, 0, 1, 1],
   [0, 0, 1, 0, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 1, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
   [0, 0, 0, 1, 0, 0, 1, 0, 1, 1]]

def seeds643_4 : List (List Nat) :=
  [[0, 0, 0, 0, 1, 0, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 1, 0, 1, 1],
   [0, 0, 0, 1, 0, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 1, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 1, 1, 1]]

theorem seeds643_exact : maximalRunSeeds [6, 4, 3] 2 = seeds643_0 ++ seeds643_1 ++ seeds643_2 ++ seeds643_3 ++ seeds643_4 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
