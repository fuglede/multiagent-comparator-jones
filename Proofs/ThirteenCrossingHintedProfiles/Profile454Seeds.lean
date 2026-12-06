import Proofs.ThirteenCrossingHintedProfiles.Profile454Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds454_0 : List (List Nat) :=
  [[0, 0, 1, 1, 1, 1, 0, 0, 1],
   [0, 1, 1, 0, 1, 0, 1, 0, 1],
   [0, 1, 0, 1, 1, 0, 1, 0, 1],
   [0, 0, 1, 1, 1, 0, 1, 0, 1]]

def seeds454_1 : List (List Nat) :=
  [[0, 1, 0, 1, 0, 1, 1, 0, 1],
   [0, 0, 1, 1, 0, 1, 1, 0, 1],
   [0, 0, 1, 0, 1, 1, 1, 0, 1]]

def seeds454_2 : List (List Nat) :=
  [[0, 0, 0, 1, 1, 1, 1, 0, 1],
   [0, 0, 1, 1, 1, 0, 0, 1, 1],
   [0, 1, 0, 1, 0, 1, 0, 1, 1]]

def seeds454_3 : List (List Nat) :=
  [[0, 0, 1, 1, 0, 1, 0, 1, 1],
   [0, 0, 1, 0, 1, 1, 0, 1, 1]]

def seeds454_4 : List (List Nat) :=
  [[0, 0, 0, 1, 1, 1, 0, 1, 1]]

def seeds454_5 : List (List Nat) :=
  [[0, 0, 1, 1, 0, 0, 1, 1, 1],
   [0, 0, 1, 0, 1, 0, 1, 1, 1]]

def seeds454_6 : List (List Nat) :=
  [[0, 0, 0, 1, 1, 0, 1, 1, 1],
   [0, 0, 1, 0, 0, 1, 1, 1, 1]]

def seeds454_7 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 1, 1, 1, 1]]

theorem seeds454_exact : maximalRunSeeds [4, 5, 4] 2 = seeds454_0 ++ seeds454_1 ++ seeds454_2 ++ seeds454_3 ++ seeds454_4 ++ seeds454_5 ++ seeds454_6 ++ seeds454_7 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
