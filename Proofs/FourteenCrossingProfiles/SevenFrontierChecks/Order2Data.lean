import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order2

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, p 4, p 3, m 5, p 4, m 5], .reverse (.mirror (.band false []
    [⟨5,6,.positive⟩, ⟨4,5,.negative⟩, ⟨5,6,.positive⟩, ⟨3,4,.negative⟩, ⟨4,5,.negative⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.negative⟩, ⟨1,2,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩,
    ⟨0,1,.negative⟩, ⟨0,1,.negative⟩] [.rewrite 5 [⟨2,4,.negative⟩,⟨2,3,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩,⟨1,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 7
    [⟨4,5,.negative⟩,⟨3,5,.negative⟩], .rewrite 2 [⟨1,2,.positive⟩,⟨1,4,.negative⟩], .rewrite 1
    [⟨2,3,.positive⟩,⟨1,4,.negative⟩], .rewrite 10 [⟨1,2,.positive⟩,⟨3,5,.negative⟩], .rewrite 1
    [⟨2,3,.positive⟩,⟨2,5,.negative⟩], .trim 3, .rewrite 2 [⟨0,2,.positive⟩,⟨0,1,.negative⟩], .rewrite 7
    [⟨1,2,.positive⟩,⟨3,4,.negative⟩], .rewrite 1 [⟨2,4,.negative⟩,⟨2,3,.negative⟩], .rewrite 1
    [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩,⟨1,2,.negative⟩], .flype 2 3 9 0, .rewrite 9
    [⟨0,2,.negative⟩,⟨0,1,.negative⟩], .rewrite 1 [], .rewrite 0 [⟨3,5,.negative⟩,⟨4,5,.positive⟩], .rewrite 8
    [⟨3,5,.negative⟩,⟨0,2,.negative⟩], .rewrite 8 [⟨3,5,.negative⟩,⟨0,1,.negative⟩], .rewrite 8
    [⟨3,5,.negative⟩,⟨0,1,.negative⟩], .rewrite 8 [⟨1,5,.negative⟩,⟨1,3,.negative⟩], .trim 3, .rewrite 5
    [⟨2,3,.negative⟩,⟨1,3,.positive⟩], .rewrite 1 [⟨3,4,.negative⟩,⟨1,3,.positive⟩]]))⟩,
  ⟨[p 0, p 0, m 1, p 0, m 1, m 2, p 1, m 3, p 2, p 4, p 3, m 5, p 4, m 5], .band false [] [⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩,
    ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨4,5,.positive⟩, ⟨3,4,.positive⟩, ⟨5,6,.negative⟩, ⟨4,5,.positive⟩,
    ⟨5,6,.negative⟩] [.rewrite 4 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 9
    [⟨0,1,.positive⟩,⟨0,2,.negative⟩], .rewrite 2 [⟨3,4,.negative⟩,⟨1,4,.negative⟩], .rewrite 1
    [⟨2,3,.positive⟩,⟨1,4,.negative⟩], .rewrite 10 [⟨3,4,.negative⟩,⟨0,2,.negative⟩], .rewrite 1
    [⟨0,3,.positive⟩,⟨0,2,.negative⟩], .trim 2, .rewrite 8 [⟨2,3,.negative⟩,⟨0,1,.positive⟩], .rewrite 1
    [⟨0,2,.positive⟩,⟨1,2,.positive⟩], .rewrite 1 [⟨2,3,.negative⟩,⟨1,2,.positive⟩], .rewrite 8
    [⟨2,3,.negative⟩,⟨0,1,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩,⟨0,1,.positive⟩]]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, p 4, m 3, m 5, p 4, m 5], .reverse (.mirror (.band false []
    [⟨5,6,.positive⟩, ⟨4,5,.negative⟩, ⟨5,6,.positive⟩, ⟨3,4,.positive⟩, ⟨4,5,.negative⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩,
    ⟨0,1,.negative⟩, ⟨0,1,.negative⟩] [.rewrite 7 [⟨1,3,.positive⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 7
    [⟨4,5,.negative⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨2,5,.negative⟩,⟨3,5,.positive⟩], .rewrite 2
    [⟨1,3,.positive⟩,⟨1,4,.negative⟩], .rewrite 11 [⟨1,3,.positive⟩,⟨1,5,.positive⟩], .trim 3, .rewrite 2
    [⟨0,2,.positive⟩,⟨0,1,.negative⟩], .rewrite 7 [⟨2,4,.negative⟩,⟨2,3,.negative⟩], .rewrite 1
    [⟨1,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩,⟨1,2,.negative⟩], .flype 2 3 9 0, .rewrite 9 [⟨0,2,.negative⟩,⟨0,1,.negative⟩], .rewrite 1 [],
    .rewrite 2 [⟨2,5,.negative⟩,⟨4,5,.positive⟩], .rewrite 6 [⟨4,5,.positive⟩,⟨0,2,.negative⟩], .rewrite 1
    [⟨3,4,.negative⟩,⟨0,2,.negative⟩], .rewrite 1 [⟨0,5,.negative⟩,⟨0,2,.negative⟩], .trim 2, .rewrite 0
    [⟨1,4,.positive⟩,⟨3,4,.positive⟩], .rewrite 7 [⟨1,4,.positive⟩,⟨0,1,.negative⟩]]))⟩,
  ⟨[p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 4, .braid 0 0 0],
    .flype 10 2 3 true, .fixed 6 [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle
    13, .braid 0 0 0], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 4, .braid 0 0 0],
    .flype 10 2 3 true, .fixed 6 [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle
    13, .braid 0 0 0], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 4, .braid 0 0 0],
    .flype 10 2 3 true, .fixed 6 [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle
    13, .braid 0 0 0], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 2, m 4, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 4, .braid 0 0 0],
    .flype 10 2 3 true, .fixed 6 [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle
    13, .braid 0 0 0], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 3, m 2, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 4, .braid 0 0 0],
    .flype 10 2 3 true, .fixed 6 [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle
    13, .braid 0 0 0], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 2, p 1, m 3, m 2, p 4, p 3, m 5, p 4, m 5], .reverse (.band false [] [⟨5,6,.negative⟩,
    ⟨4,5,.positive⟩, ⟨5,6,.negative⟩, ⟨3,4,.positive⟩, ⟨4,5,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.negative⟩,
    ⟨1,2,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩] [.rewrite 10 [⟨0,2,.positive⟩,⟨0,1,.negative⟩], .rewrite 1 [], .rewrite 3
    [⟨3,4,.positive⟩,⟨5,6,.negative⟩], .rewrite 1 [⟨4,5,.positive⟩,⟨4,6,.negative⟩], .rewrite 10
    [⟨3,4,.positive⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨4,5,.positive⟩,⟨3,4,.positive⟩], .rewrite 10
    [⟨3,4,.positive⟩,⟨5,6,.negative⟩], .rewrite 1 [⟨4,5,.positive⟩,⟨4,6,.negative⟩], .trim 5, .rewrite 1
    [⟨4,5,.negative⟩,⟨3,5,.positive⟩], .rewrite 2 [⟨3,4,.negative⟩,⟨2,4,.negative⟩], .rewrite 10
    [⟨3,4,.negative⟩,⟨4,5,.positive⟩], .flype 9 2 3 5, .rewrite 0 [⟨3,5,.negative⟩,⟨4,5,.positive⟩], .rewrite 1 [],
    .rewrite 1 [⟨1,2,.positive⟩,⟨1,4,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩,⟨1,4,.negative⟩], .rewrite 5
    [⟨4,5,.negative⟩,⟨3,4,.positive⟩], .rewrite 1 [⟨4,5,.negative⟩,⟨3,5,.positive⟩], .rewrite 1
    [⟨1,2,.positive⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨2,5,.negative⟩,⟨3,5,.positive⟩], .trim 3, .rewrite 5
    [⟨1,2,.positive⟩,⟨3,4,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩,⟨3,4,.negative⟩]])⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 2, p 1, p 3, m 2, p 4, m 3, m 5, p 4, m 5], .reverse (.band false [] [⟨5,6,.negative⟩,
    ⟨4,5,.positive⟩, ⟨5,6,.negative⟩, ⟨3,4,.negative⟩, ⟨4,5,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩,
    ⟨1,2,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩] [.rewrite 10 [⟨0,2,.positive⟩,⟨0,1,.negative⟩], .rewrite 1 [], .rewrite 2
    [⟨5,6,.negative⟩,⟨4,6,.positive⟩], .rewrite 1 [⟨3,6,.negative⟩,⟨4,6,.positive⟩], .rewrite 3
    [⟨2,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 11 [⟨2,4,.positive⟩,⟨2,5,.positive⟩], .rewrite 11
    [⟨2,4,.positive⟩,⟨2,6,.positive⟩], .trim 4, .rewrite 9 [⟨3,5,.negative⟩,⟨3,4,.negative⟩], .rewrite 1
    [⟨2,5,.positive⟩,⟨3,4,.negative⟩], .rewrite 9 [⟨3,4,.negative⟩,⟨4,5,.negative⟩], .rewrite 1
    [⟨2,4,.positive⟩,⟨4,5,.negative⟩], .trim 5, .rewrite 0 [⟨2,3,.positive⟩,⟨3,4,.negative⟩], .rewrite 8
    [⟨2,3,.positive⟩,⟨3,4,.negative⟩]])⟩
]

def pending : List (BraidWord 6) := [
  [p 0, p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, p 4, p 3, m 5, p 4, m 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4616, 4628, 4648, 4660, 4680, 4692, 4712, 4724, 4744, 4756, 4776, 4788, 4808, 4820, 4840, 4852, 4872,
   4884, 4904, 4916, 4936, 4948, 4968, 4980, 5000, 5012, 5032, 5044, 5064, 5076, 5108, 5640, 5652, 5672,
   5684, 5704, 5716, 5736, 5748, 5768, 5800, 5812, 5832, 5844, 5864, 5876, 5896, 5908, 5928, 5940, 5960,
   5972, 6004, 6024, 6036, 6056, 6068, 6088, 6100, 6120, 6132, 10248, 10260, 10280, 10292, 10312, 10324,
   10344, 10376, 10388, 10408, 10440, 10452, 10472, 10484, 10504, 10516, 10536, 10548, 10568, 10600,
   10612, 10632, 10676, 10696, 10708, 10728, 10740, 11272, 11284, 11304, 11336, 11348, 11368, 11380,
   11400, 11412, 11432, 11444, 11464, 11476, 11496, 11508, 11528, 11572, 11592, 11604, 11624, 11636,
   11656, 11668, 11688, 11700, 11720, 11732, 11752, 11764]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order2
