import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order32

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 5, 4, 3, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, m 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 9, .exposeCycle
    5], .fixed 6 [.cycle 13, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 8, .braid 0 0 0],
    .fixed 6 [.cycle 3, .braid 0 0 1], .fixed 6 [.cycle 7, .exposeCycle 7], .fixed 6 [.cycle 6, .braid 0 0 2],
    .fixed 6 [.cycle 3, .braid 0 1 1], .fixed 6 [.cycle 1, .braid 0 0 1], .trim 1 false]⟩,
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, p 3, m 2, m 4, p 3, p 5, m 4, m 3, p 5], .reverse (.band false [] [⟨5,6,.positive⟩,
    ⟨3,4,.negative⟩, ⟨4,5,.negative⟩, ⟨5,6,.positive⟩, ⟨3,4,.positive⟩, ⟨4,5,.negative⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.positive⟩] [.rewrite 6 [⟨2,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 1 [], .rewrite 6
    [⟨3,5,.negative⟩,⟨3,4,.negative⟩], .rewrite 1 [⟨5,6,.positive⟩,⟨3,4,.negative⟩], .rewrite 1 [], .rewrite 0
    [⟨2,4,.positive⟩,⟨2,5,.negative⟩], .trim 4])⟩,
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, p 3, p 2, m 4, m 3, p 5, m 4, m 3, p 5], .reverse (.band false [] [⟨5,6,.positive⟩,
    ⟨3,4,.negative⟩, ⟨4,5,.negative⟩, ⟨5,6,.positive⟩, ⟨3,4,.negative⟩, ⟨4,5,.negative⟩, ⟨2,3,.positive⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.positive⟩] [.rewrite 4 [⟨3,5,.negative⟩,⟨3,4,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,⟨2,4,.negative⟩],
    .rewrite 1 [⟨3,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 1 [], .rewrite 6 [⟨3,5,.negative⟩,⟨3,4,.negative⟩],
    .rewrite 1 [⟨5,6,.positive⟩,⟨3,4,.negative⟩], .flype 1 1 3 4, .rewrite 0 [⟨4,5,.negative⟩,⟨3,4,.positive⟩],
    .rewrite 1 [⟨2,4,.positive⟩,⟨3,4,.positive⟩], .rewrite 1 [], .rewrite 8 [⟨2,4,.positive⟩,⟨2,5,.negative⟩],
    .trim 4])⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [2322, 2386, 2450, 2514, 2834, 2898, 2962, 6418, 6482, 6610, 6994, 7058, 7122, 9234, 9298, 9362, 9426,
   9746, 9810, 9874, 9938, 13330, 13394, 13458, 13522, 13842, 13906, 13970, 14034]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order32
