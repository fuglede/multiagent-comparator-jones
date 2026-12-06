import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order25

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 4, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, m 2, p 4, m 3, p 4, p 5, m 4, p 5], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩, ⟨4,5,.positive⟩, ⟨3,4,.negative⟩, ⟨4,5,.positive⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩,
    ⟨5,6,.positive⟩] [.rewrite 3 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 2
    [⟨3,5,.negative⟩,⟨4,5,.positive⟩], .rewrite 9 [⟨1,4,.positive⟩,⟨1,3,.negative⟩], .rewrite 2
    [⟨3,5,.negative⟩,⟨2,5,.negative⟩], .rewrite 11 [⟨1,5,.negative⟩,⟨1,3,.negative⟩], .trim 3, .rewrite 3
    [⟨3,5,.negative⟩,⟨4,5,.positive⟩], .rewrite 10 [⟨4,5,.negative⟩,⟨3,4,.positive⟩], .flype 2 2 9 5, .rewrite 9
    [⟨3,5,.positive⟩,⟨4,5,.positive⟩], .rewrite 1 [], .rewrite 3 [⟨3,4,.negative⟩,⟨1,3,.positive⟩], .rewrite 2
    [⟨3,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 3 [⟨0,1,.positive⟩,⟨3,5,.positive⟩], .rewrite 1
    [⟨1,2,.negative⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩,⟨3,5,.positive⟩], .rewrite 1
    [⟨3,4,.negative⟩,⟨4,5,.positive⟩]]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4618, 4634, 4650, 4666, 4698, 4714, 4730, 4746, 4778, 4794, 4810, 4826, 4842, 4858, 5386, 5402, 5418,
   5434, 5450, 5466, 5482, 5498, 5514, 5530, 5546, 5562, 5578, 5594, 5610, 5626, 10762, 10778, 10794,
   10810, 10826, 10842, 10858, 10874, 10890, 10906, 10922, 10938, 10954, 10970, 10986, 11002, 11530,
   11546, 11562, 11578, 11594, 11610, 11626, 11642, 11658, 11674, 11690, 11706, 11722, 11738, 11754,
   11770]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order25
