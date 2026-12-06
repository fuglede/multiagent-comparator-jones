import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order12

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 2, 1, 2, 1, 3, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, p 1, m 3, m 2, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 4, .braid 0 0 0],
    .fixed 6 [.cycle 12, .exposeCycle 1], .fixed 6 [.cycle 0, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 8],
    .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, p 1, m 3, p 2, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 4, .braid 0 0 0],
    .fixed 6 [.cycle 12, .exposeCycle 1], .fixed 6 [.cycle 0, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 8],
    .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, p 1, p 3, m 2, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 4, .braid 0 0 0],
    .fixed 6 [.cycle 12, .exposeCycle 1], .fixed 6 [.cycle 0, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 8],
    .trim 1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4626, 4650, 4690, 4714, 4754, 4778, 4818, 4842, 4882, 4906, 4946, 4970, 5010, 5034, 5074, 5098, 5650,
   5674, 5714, 5738, 5802, 5842, 5866, 5906, 5930, 5970, 5994, 6034, 6058, 6098, 6122, 10258, 10282,
   10322, 10346, 10386, 10410, 10450, 10474, 10514, 10538, 10578, 10602, 10666, 10706, 10730, 11282,
   11306, 11346, 11370, 11410, 11434, 11474, 11498, 11562, 11602, 11626, 11666, 11690, 11730, 11754]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order12
