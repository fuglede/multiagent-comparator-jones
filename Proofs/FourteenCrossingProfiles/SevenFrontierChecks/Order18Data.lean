import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order18

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 4, 3, 2, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 4, p 3, m 2, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 4, p 3, m 2, p 3, p 5, m 4, p 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4746, 4762, 4794, 4826, 4842, 4858, 5514, 5530, 5546, 5562, 5578, 5594, 5610, 5626, 10762, 10778,
   10794, 10810, 10826, 10842, 10858, 10874, 11530, 11546, 11562, 11578, 11594, 11610, 11626, 11642]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order18
