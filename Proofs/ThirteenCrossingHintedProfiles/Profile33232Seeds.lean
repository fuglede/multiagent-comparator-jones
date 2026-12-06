import Proofs.ThirteenCrossingHintedProfiles.Profile33232Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds33232_0 : List (List Nat) :=
  [[0, 2, 1, 0, 2, 1, 0, 1]]

def seeds33232_1 : List (List Nat) :=
  [[0, 2, 1, 0, 1, 0, 2, 1]]

def seeds33232_2 : List (List Nat) :=
  [[0, 1, 0, 2, 1, 0, 2, 1]]

def seeds33232_3 : List (List Nat) :=
  [[0, 1, 0, 2, 1, 0, 1, 2]]

def seeds33232_4 : List (List Nat) :=
  [[0, 1, 0, 1, 0, 2, 1, 2]]

def seeds33232_5 : List (List Nat) :=
  [[0, 0, 2, 1, 2, 1, 0, 1]]

def seeds33232_6 : List (List Nat) :=
  [[0, 0, 2, 1, 1, 0, 2, 1]]

def seeds33232_7 : List (List Nat) :=
  [[0, 0, 1, 2, 1, 0, 2, 1]]

def seeds33232_8 : List (List Nat) :=
  [[0, 0, 1, 2, 1, 0, 1, 2]]

def seeds33232_9 : List (List Nat) :=
  [[0, 0, 1, 1, 0, 2, 1, 2]]

def seeds33232_10 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 2, 1, 1]]

def seeds33232_11 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 1, 2, 1]]

def seeds33232_12 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 1, 2, 1]]

def seeds33232_13 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 1, 1, 2]]

def seeds33232_14 : List (List Nat) :=
  [[0, 0, 1, 0, 1, 2, 1, 2]]

theorem seeds33232_exact : maximalRunSeeds [3, 3, 2, 3, 2] 3 = seeds33232_0 ++ seeds33232_1 ++ seeds33232_2 ++ seeds33232_3 ++ seeds33232_4 ++ seeds33232_5 ++ seeds33232_6 ++ seeds33232_7 ++ seeds33232_8 ++ seeds33232_9 ++ seeds33232_10 ++ seeds33232_11 ++ seeds33232_12 ++ seeds33232_13 ++ seeds33232_14 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
