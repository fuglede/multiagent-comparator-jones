import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order15

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 2, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, m 4, p 3, p 2, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 2, .exposeCycle 9], .fixed 6 [.cycle 5, .braid 0 3 4], .fixed 6 [.cycle 2, .braid 0 3 3],
    .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 2, .braid 3 3 3],
    .fixed 6 [.cycle 4, .braid 1 3 6], .fixed 6 [.cycle 12, .braid 1 1 1], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, m 3, p 2, m 4, p 3, p 2, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 7, .exposeCycle
    7], .fixed 6 [.cycle 13, .exposeCycle 2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 9, .braid 0 0 0],
    .fixed 6 [.cycle 3, .braid 0 0 0], .fixed 6 [.cycle 7, .braid 0 0 5], .fixed 6 [.cycle 7, .braid 0 0 1], .fixed
    6 [.cycle 2, .braid 0 0 0], .flype 4 2 3 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 12, .cancel
    0 1]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, m 2, m 4, p 3, p 2, p 5, m 4, p 5], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩, ⟨4,5,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩,
    ⟨5,6,.positive⟩] [.rewrite 3 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 1
    [⟨4,5,.negative⟩,⟨2,3,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 1 [], .rewrite 6
    [⟨1,4,.positive⟩,⟨1,3,.negative⟩], .trim 3]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, m 4, p 3, p 2, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, m 4, m 3, p 2, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, m 4, p 3, m 2, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, m 4, m 3, p 2, p 5, m 4, p 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4362, 4378, 4394, 4426, 4458, 4474, 4490, 4522, 4538, 4570, 4586, 4602, 4874, 4906, 4922, 4938, 4954,
   4970, 4986, 5018, 5034, 5050, 5066, 5082, 5098, 5114, 5402, 5418, 5434, 5450, 5466, 5482, 5498, 5514,
   5530, 5546, 5562, 5578, 5594, 5610, 5626, 5898, 5914, 5930, 5946, 5962, 5978, 5994, 6010, 6026, 6042,
   6058, 6074, 6090, 6106, 6122, 6138, 10250, 10266, 10282, 10298, 10314, 10330, 10346, 10362, 10378,
   10394, 10410, 10426, 10442, 10458, 10474, 10490, 10762, 10778, 10794, 10810, 10826, 10842, 10858,
   10874, 10890, 10906, 10922, 10938, 10954, 10970, 10986, 11002, 11274, 11290, 11306, 11322, 11338,
   11354, 11370, 11386, 11402, 11418, 11434, 11450, 11466, 11482, 11498, 11514, 11786, 11802, 11818,
   11834, 11850, 11866, 11882, 11898, 11914, 11930, 11946, 11962, 11978, 11994, 12010, 12026]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order15
