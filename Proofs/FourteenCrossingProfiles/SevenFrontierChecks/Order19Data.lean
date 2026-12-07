import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order19

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 3, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 3, p 2, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4618, 4634, 4650, 4666, 4810, 4826, 4842, 4858, 4874, 4890, 4906, 4922, 5066, 5082, 5098, 5114, 5642,
   5658, 5674, 5690, 5834, 5850, 5866, 5882, 5898, 5914, 5930, 5946, 6090, 6106, 6122, 6138, 10250,
   10266, 10282, 10298, 10442, 10458, 10474, 10490, 10506, 10522, 10538, 10554, 10698, 10714, 10730,
   10746, 11274, 11290, 11306, 11322, 11482, 11498, 11514, 11530, 11546, 11562, 11578, 11722, 11738,
   11754, 11770]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order19
