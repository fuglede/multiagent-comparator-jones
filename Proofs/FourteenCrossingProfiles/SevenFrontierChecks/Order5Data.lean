import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order5

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, p 2, m 3, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, p 3, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, p 3, m 2, p 3, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, p 2, m 3, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, p 3, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, p 2, m 3, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 3, p 2, m 3, p 4, p 3, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, p 3, m 2, p 3, m 4, m 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, p 1, m 3, p 2, m 3, m 4, p 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 3, .exposeCycle 1], .fixed 6 [.cycle 0, .exposeCycle 2], .fixed 6
    [.cycle 1, .braid 0 0 6], .fixed 6 [.cycle 11, .braid 0 0 1], .fixed 6 [.cycle 2, .braid 1 1 8], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, p 1, p 3, m 2, p 3, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 8, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .flype 4 2 3 true, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 12,
    .braid 2 2 2], .fixed 6 [.cycle 2, .exposeCycle 4], .fixed 6 [.cycle 0, .exposeCycle 5], .fixed 6 [.cycle 2,
    .braid 0 3 4], .fixed 6 [.cycle 12, .braid 1 1 1], .trim 1 false]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 3, p 2, m 3, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 1, m 3, p 2, m 3, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, p 2, m 3, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, p 1, m 3, p 2, m 3, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4736, 4740, 4744, 4748, 4752, 4756, 4760, 4764, 4768, 4772, 4776, 4780, 4784, 4788, 4792, 4796, 4928,
   4932, 4936, 4940, 4944, 4948, 4956, 4960, 4964, 4968, 4972, 4976, 4980, 4984, 4988, 5760, 5764, 5768,
   5772, 5776, 5780, 5792, 5796, 5800, 5808, 5812, 5952, 5956, 5960, 5964, 5972, 5976, 5980, 5984, 5988,
   5992, 5996, 6000, 6004, 6008, 6012, 10368, 10372, 10376, 10380, 10384, 10388, 10392, 10396, 10400,
   10404, 10408, 10412, 10416, 10420, 10424, 10428, 10560, 10564, 10576, 10584, 10588, 10592, 10596,
   10612, 10616, 11392, 11396, 11400, 11404, 11408, 11412, 11416, 11420, 11424, 11428, 11432, 11436,
   11440, 11444, 11448, 11452, 11584, 11588, 11592, 11596, 11600, 11604, 11608, 11612, 11616, 11620,
   11624, 11628, 11632, 11636, 11640, 11644]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order5
