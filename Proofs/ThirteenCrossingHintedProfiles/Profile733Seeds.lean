import Proofs.ThirteenCrossingHintedProfiles.Profile733Rows

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds733_0 : List (List Nat) :=
  [[0, 0, 0, 1, 0, 1, 0, 0, 0, 1],
   [0, 0, 0, 0, 1, 1, 0, 0, 0, 1],
   [0, 0, 0, 1, 0, 0, 1, 0, 0, 1]]

def seeds733_1 : List (List Nat) :=
  [[0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 1, 1, 0, 0, 1],
   [0, 0, 0, 1, 0, 0, 0, 1, 0, 1]]

def seeds733_2 : List (List Nat) :=
  [[0, 0, 0, 0, 1, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 1, 1, 0, 1]]

def seeds733_3 : List (List Nat) :=
  [[0, 0, 0, 0, 1, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 1, 0, 1, 1]]

theorem seeds733_exact : maximalRunSeeds [7, 3, 3] 2 = seeds733_0 ++ seeds733_1 ++ seeds733_2 ++ seeds733_3 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
