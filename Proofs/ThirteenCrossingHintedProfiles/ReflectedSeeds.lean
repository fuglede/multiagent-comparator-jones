import Proofs.ThirteenCrossingOrderCover

/-! Independent unsigned seed batches for the reflected four-strand covers. -/

namespace Jones.ThirteenCrossing.HintedProfiles

def seeds283_0 : List (List Nat) :=
  [[0, 1, 1, 1, 1, 1, 1, 1, 0, 1],
   [0, 1, 1, 1, 1, 1, 1, 0, 1, 1],
   [0, 1, 1, 1, 1, 1, 0, 1, 1, 1]]

def seeds283_1 : List (List Nat) :=
  [[0, 1, 1, 1, 1, 0, 1, 1, 1, 1],
   [0, 1, 1, 1, 0, 1, 1, 1, 1, 1],
   [0, 1, 1, 0, 1, 1, 1, 1, 1, 1]]

def seeds283_2 : List (List Nat) :=
  [[0, 1, 0, 1, 1, 1, 1, 1, 1, 1]]

theorem seeds283_exact : maximalRunSeeds [2, 8, 3] 2 = seeds283_0 ++ seeds283_1 ++ seeds283_2 := by
  decide +kernel

def seeds355_0 : List (List Nat) :=
  [[0, 1, 1, 1, 0, 1, 0, 1],
   [0, 1, 1, 0, 1, 1, 0, 1],
   [0, 1, 0, 1, 1, 1, 0, 1],
   [0, 0, 1, 1, 1, 1, 0, 1]]

def seeds355_1 : List (List Nat) :=
  [[0, 1, 1, 0, 1, 0, 1, 1],
   [0, 1, 0, 1, 1, 0, 1, 1],
   [0, 0, 1, 1, 1, 0, 1, 1],
   [0, 1, 0, 1, 0, 1, 1, 1]]

def seeds355_2 : List (List Nat) :=
  [[0, 0, 1, 1, 0, 1, 1, 1],
   [0, 0, 1, 0, 1, 1, 1, 1]]

theorem seeds355_exact : maximalRunSeeds [3, 5, 5] 2 = seeds355_0 ++ seeds355_1 ++ seeds355_2 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
