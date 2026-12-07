import Proofs.ThirteenCrossingHintedProfiles.Profile23332Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds23332_0 : List (List Nat) :=
  [[0, 2, 2, 1, 2, 1, 0, 1],
   [0, 2, 1, 2, 2, 1, 0, 1],
   [0, 2, 2, 1, 1, 0, 2, 1]]

def seeds23332_1 : List (List Nat) :=
  [[0, 2, 1, 2, 1, 0, 2, 1],
   [0, 1, 2, 2, 1, 0, 2, 1],
   [0, 2, 1, 1, 0, 2, 2, 1]]

def seeds23332_2 : List (List Nat) :=
  [[0, 1, 2, 1, 0, 2, 2, 1],
   [0, 2, 1, 2, 1, 0, 1, 2],
   [0, 1, 2, 2, 1, 0, 1, 2]]

def seeds23332_3 : List (List Nat) :=
  [[0, 2, 1, 1, 0, 2, 1, 2],
   [0, 1, 2, 1, 0, 2, 1, 2],
   [0, 1, 1, 0, 2, 2, 1, 2]]

def seeds23332_4 : List (List Nat) :=
  [[0, 1, 2, 1, 0, 1, 2, 2],
   [0, 1, 1, 0, 2, 1, 2, 2],
   [0, 2, 2, 1, 0, 2, 1, 1]]

def seeds23332_5 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 2, 1, 1],
   [0, 2, 2, 1, 0, 1, 2, 1],
   [0, 2, 1, 0, 2, 1, 2, 1]]

def seeds23332_6 : List (List Nat) :=
  [[0, 1, 0, 2, 2, 1, 2, 1],
   [0, 2, 1, 0, 1, 2, 2, 1],
   [0, 1, 0, 2, 1, 2, 2, 1]]

def seeds23332_7 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 1, 1, 2],
   [0, 1, 0, 2, 2, 1, 1, 2],
   [0, 2, 1, 0, 1, 2, 1, 2]]

def seeds23332_8 : List (List Nat) :=
  [[0, 1, 0, 2, 1, 2, 1, 2],
   [0, 1, 0, 1, 2, 2, 1, 2],
   [0, 1, 0, 2, 1, 1, 2, 2]]

def seeds23332_9 : List (List Nat) :=
  [[0, 1, 0, 1, 2, 1, 2, 2]]

theorem seeds23332_exact : maximalRunSeeds [2, 3, 3, 3, 2] 3 = seeds23332_0 ++ seeds23332_1 ++ seeds23332_2 ++ seeds23332_3 ++ seeds23332_4 ++ seeds23332_5 ++ seeds23332_6 ++ seeds23332_7 ++ seeds23332_8 ++ seeds23332_9 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
