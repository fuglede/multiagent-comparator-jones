import Proofs.ThirteenCrossingHintedProfiles.Profile32422Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds32422_0 : List (List Nat) :=
  [[0, 0, 2, 2, 2, 1, 0, 2, 1]]

def seeds32422_1 : List (List Nat) :=
  [[0, 0, 2, 2, 1, 0, 2, 2, 1]]

def seeds32422_2 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 2, 2, 2, 1]]

def seeds32422_3 : List (List Nat) :=
  [[0, 0, 2, 2, 1, 0, 2, 1, 2]]

def seeds32422_4 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 2, 2, 1, 2]]

def seeds32422_5 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 2, 2, 1, 2]]

def seeds32422_6 : List (List Nat) :=
  [[0, 0, 2, 1, 0, 2, 1, 2, 2]]

def seeds32422_7 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 2, 1, 2, 2]]

def seeds32422_8 : List (List Nat) :=
  [[0, 0, 1, 0, 2, 1, 2, 2, 2]]

theorem seeds32422_exact : maximalRunSeeds [3, 2, 4, 2, 2] 3 = seeds32422_0 ++ seeds32422_1 ++ seeds32422_2 ++ seeds32422_3 ++ seeds32422_4 ++ seeds32422_5 ++ seeds32422_6 ++ seeds32422_7 ++ seeds32422_8 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
