import Proofs.ThirteenCrossingHintedProfiles.Profile364Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds364_0 : List (List Nat) :=
  [[0, 1, 1, 1, 1, 0, 1, 0, 1],
   [0, 1, 1, 1, 0, 1, 1, 0, 1],
   [0, 1, 1, 0, 1, 1, 1, 0, 1],
   [0, 1, 0, 1, 1, 1, 1, 0, 1],
   [0, 0, 1, 1, 1, 1, 1, 0, 1]]

def seeds364_1 : List (List Nat) :=
  [[0, 1, 1, 1, 0, 1, 0, 1, 1],
   [0, 1, 1, 0, 1, 1, 0, 1, 1],
   [0, 1, 0, 1, 1, 1, 0, 1, 1],
   [0, 0, 1, 1, 1, 1, 0, 1, 1]]

def seeds364_2 : List (List Nat) :=
  [[0, 1, 1, 0, 1, 0, 1, 1, 1],
   [0, 1, 0, 1, 1, 0, 1, 1, 1],
   [0, 0, 1, 1, 1, 0, 1, 1, 1]]

def seeds364_3 : List (List Nat) :=
  [[0, 1, 0, 1, 0, 1, 1, 1, 1],
   [0, 0, 1, 1, 0, 1, 1, 1, 1]]

def seeds364_4 : List (List Nat) :=
  [[0, 0, 1, 0, 1, 1, 1, 1, 1]]

theorem seeds364_exact : maximalRunSeeds [3, 6, 4] 2 = seeds364_0 ++ seeds364_1 ++ seeds364_2 ++ seeds364_3 ++ seeds364_4 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
