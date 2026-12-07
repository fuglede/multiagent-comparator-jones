import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order26

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 2, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, m 3, m 2, m 4, m 3, p 2, p 5, m 4, p 5], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.negative⟩, ⟨4,5,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩,
    ⟨5,6,.positive⟩] [.rewrite 7 [⟨4,5,.negative⟩,⟨2,3,.negative⟩], .rewrite 1 [⟨2,4,.negative⟩,⟨2,3,.negative⟩],
    .rewrite 1 [], .rewrite 8 [⟨3,4,.negative⟩,⟨2,4,.positive⟩], .rewrite 11 [⟨3,4,.negative⟩,⟨1,2,.negative⟩],
    .rewrite 11 [⟨3,4,.negative⟩,⟨2,4,.positive⟩], .trim 3]⟩,
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, p 3, m 2, m 4, p 3, m 2, p 5, m 4, p 5], .reverse (.band false [] [⟨5,6,.positive⟩,
    ⟨4,5,.negative⟩, ⟨5,6,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨4,5,.negative⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.positive⟩] [.rewrite 6 [⟨2,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 1 [], .rewrite 0
    [⟨1,3,.positive⟩,⟨1,2,.negative⟩], .rewrite 8 [⟨2,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 1
    [⟨4,5,.negative⟩,⟨2,3,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩,⟨3,4,.negative⟩], .rewrite 1
    [⟨1,3,.positive⟩,⟨1,4,.negative⟩], .trim 3, .rewrite 0 [⟨2,3,.negative⟩,⟨1,3,.negative⟩], .rewrite 10 []])⟩,
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, p 3, p 2, m 4, m 3, m 2, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 5, .braid 0 0 0],
    .fixed 6 [.cycle 0, .exposeCycle 9], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 2, .braid 0 1 1],
    .fixed 6 [.cycle 0, .braid 3 4 5], .fixed 6 [.cycle 5, .exposeCycle 5], .fixed 6 [.cycle 1, .braid 0 4 8],
    .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1 false]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, m 1, p 0, p 2, m 1, p 2, m 3, p 2, m 4, p 3, m 2, p 5, m 4, p 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4370, 4434, 4498, 4562, 4882, 4946, 5010, 5394, 5586, 5970, 6034, 6098, 10258, 10322, 10386, 10450,
   10770, 10834, 10898, 10962, 11282, 11346, 11410, 11474, 11794, 11858, 11922, 11986]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order26
