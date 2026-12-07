import Proofs.ThirteenCrossingOrderCover

namespace Jones.ThirteenCrossing.EmptyProfiles

def first274 : List (List Nat) :=
  [[0,1,1,1,1,1,1,0,1], [0,1,1,1,1,1,0,1,1], [0,1,1,1,1,0,1,1,1]]

def last274 : List (List Nat) :=
  [[0,1,1,1,0,1,1,1,1], [0,1,1,0,1,1,1,1,1], [0,1,0,1,1,1,1,1,1]]

theorem seeds274 : maximalRunSeeds [2,7,4] 2 = first274 ++ last274 := by
  decide +kernel

end Jones.ThirteenCrossing.EmptyProfiles
