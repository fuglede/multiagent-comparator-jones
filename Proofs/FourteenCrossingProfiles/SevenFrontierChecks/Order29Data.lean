import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order29

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 2, 1, 2, 3, 4, 3, 2, 5, 4, 3, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, m 3, m 4, m 3, p 2, p 5, m 4, p 3, p 5], .reverse (.mirror (.band false []
    [⟨5,6,.negative⟩, ⟨3,4,.negative⟩, ⟨4,5,.positive⟩, ⟨5,6,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩,
    ⟨4,5,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨2,3,.negative⟩, ⟨0,1,.negative⟩,
    ⟨1,2,.positive⟩, ⟨0,1,.negative⟩] [.rewrite 1 [⟨3,5,.positive⟩,⟨3,4,.negative⟩], .rewrite 1
    [⟨5,6,.negative⟩,⟨3,4,.negative⟩], .rewrite 4 [⟨3,4,.positive⟩,⟨3,5,.positive⟩], .flype 13 2 12 4, .rewrite 12
    [⟨2,4,.negative⟩,⟨3,4,.positive⟩], .rewrite 1 [], .rewrite 10 [⟨2,4,.negative⟩,⟨2,3,.positive⟩], .trim 4]))⟩,
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, m 3, m 4, p 3, m 2, p 5, m 4, p 3, p 5], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩,
    ⟨4,5,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩, ⟨3,4,.positive⟩,
    ⟨5,6,.positive⟩] [.rewrite 6 [⟨3,5,.negative⟩,⟨3,4,.negative⟩], .rewrite 1 [], .rewrite 2
    [⟨3,4,.positive⟩,⟨3,5,.negative⟩], .trim 4]⟩,
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, p 3, m 4, m 3, m 2, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 6, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 1 1], .fixed 6 [.cycle 5, .braid 0 6 7], .exchange 1 11 false, .fixed 6 [.cycle 0,
    .braid 0 0 0], .fixed 6 [.cycle 11, .cancel 0 2]]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [2194, 2258, 2450, 2706, 2962, 3026, 6290, 6354, 6546, 6610, 6802, 6866, 7122, 9234, 9298, 9490, 9554,
   9746, 9810, 10002, 10066, 13330, 13394, 13586, 13650, 13842, 13906, 14098, 14162]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order29
