import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order1

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 3, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 1, m 3, p 2, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 1, p 3, p 2, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, p 1, m 3, m 2, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, p 1, m 3, p 2, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, p 1, p 3, m 2, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 3, m 2, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 1, p 3, m 2, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, p 1, m 3, m 2, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, m 1, m 3, p 2, m 4, p 3, p 5, m 4, p 5], .reverse (.mirror (.band false []
    [⟨5,6,.negative⟩, ⟨4,5,.positive⟩, ⟨5,6,.negative⟩, ⟨3,4,.negative⟩, ⟨4,5,.positive⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨1,2,.positive⟩, ⟨1,2,.positive⟩, ⟨2,3,.negative⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩,
    ⟨0,1,.negative⟩, ⟨0,1,.negative⟩] [.rewrite 1 [⟨5,6,.negative⟩,⟨4,6,.positive⟩], .rewrite 1
    [⟨3,6,.negative⟩,⟨4,6,.positive⟩], .rewrite 3 [⟨2,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 13
    [⟨2,4,.positive⟩,⟨2,5,.positive⟩], .rewrite 13 [⟨2,4,.positive⟩,⟨2,6,.positive⟩], .trim 4, .rewrite 11
    [⟨3,5,.negative⟩,⟨3,4,.negative⟩], .rewrite 1 [⟨2,5,.positive⟩,⟨3,4,.negative⟩], .rewrite 11
    [⟨3,4,.negative⟩,⟨4,5,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩,⟨4,5,.negative⟩], .trim 5, .rewrite 0
    [⟨2,3,.positive⟩,⟨3,4,.negative⟩], .rewrite 10 [⟨2,3,.positive⟩,⟨3,4,.negative⟩]]))⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 1, m 3, m 2, p 4, p 3, m 5, p 4, m 5], .reverse (.band false [] [⟨5,6,.negative⟩,
    ⟨4,5,.positive⟩, ⟨5,6,.negative⟩, ⟨3,4,.positive⟩, ⟨4,5,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩] [.rewrite 10 [⟨0,2,.positive⟩,⟨0,1,.negative⟩], .rewrite 1 [], .rewrite 3
    [⟨3,4,.positive⟩,⟨5,6,.negative⟩], .rewrite 1 [⟨4,5,.positive⟩,⟨4,6,.negative⟩], .rewrite 10
    [⟨3,4,.positive⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨4,5,.positive⟩,⟨3,4,.positive⟩], .rewrite 10
    [⟨3,4,.positive⟩,⟨5,6,.negative⟩], .rewrite 1 [⟨4,5,.positive⟩,⟨4,6,.negative⟩], .trim 5, .rewrite 1
    [⟨4,5,.negative⟩,⟨3,5,.positive⟩], .rewrite 2 [⟨3,4,.negative⟩,⟨2,4,.negative⟩], .rewrite 10
    [⟨3,4,.negative⟩,⟨4,5,.positive⟩], .flype 9 2 3 5, .rewrite 0 [⟨3,5,.negative⟩,⟨4,5,.positive⟩], .rewrite 1 [],
    .rewrite 4 [⟨0,2,.positive⟩,⟨0,3,.negative⟩], .rewrite 2 [⟨3,4,.positive⟩,⟨0,1,.positive⟩], .rewrite 1
    [⟨3,5,.negative⟩,⟨0,1,.positive⟩], .rewrite 7 [⟨0,4,.positive⟩,⟨0,3,.negative⟩], .rewrite 1
    [⟨0,5,.negative⟩,⟨0,3,.negative⟩], .trim 3, .rewrite 4 [⟨0,1,.positive⟩,⟨1,2,.negative⟩], .rewrite 2
    [⟨3,4,.negative⟩,⟨0,3,.positive⟩]])⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 1, m 3, p 2, p 4, m 3, m 5, p 4, m 5], .reverse (.band false [] [⟨5,6,.negative⟩,
    ⟨4,5,.positive⟩, ⟨5,6,.negative⟩, ⟨3,4,.negative⟩, ⟨4,5,.positive⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩] [.rewrite 10 [⟨0,2,.positive⟩,⟨0,1,.negative⟩], .rewrite 1 [], .rewrite 6
    [⟨3,4,.negative⟩,⟨2,4,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩,⟨2,4,.positive⟩], .rewrite 1
    [⟨1,4,.negative⟩,⟨2,4,.positive⟩], .rewrite 2 [⟨0,2,.positive⟩,⟨0,3,.negative⟩], .rewrite 11
    [⟨0,2,.positive⟩,⟨0,4,.positive⟩], .trim 2, .rewrite 0 [⟨0,2,.negative⟩,⟨2,3,.positive⟩], .rewrite 1
    [⟨0,1,.positive⟩,⟨2,3,.positive⟩], .rewrite 10 [⟨1,2,.positive⟩,⟨0,2,.negative⟩], .trim 0, .rewrite 6
    [⟨0,1,.negative⟩,⟨1,2,.negative⟩]])⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 1, p 3, m 2, p 4, m 3, m 5, p 4, m 5], .reverse (.band false [] [⟨5,6,.negative⟩,
    ⟨4,5,.positive⟩, ⟨5,6,.negative⟩, ⟨3,4,.negative⟩, ⟨4,5,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩] [.rewrite 10 [⟨0,2,.positive⟩,⟨0,1,.negative⟩], .rewrite 1 [], .rewrite 2
    [⟨5,6,.negative⟩,⟨4,6,.positive⟩], .rewrite 1 [⟨3,6,.negative⟩,⟨4,6,.positive⟩], .rewrite 3
    [⟨2,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 11 [⟨2,4,.positive⟩,⟨2,5,.positive⟩], .rewrite 11
    [⟨2,4,.positive⟩,⟨2,6,.positive⟩], .trim 4, .rewrite 9 [⟨3,5,.negative⟩,⟨3,4,.negative⟩], .rewrite 1
    [⟨2,5,.positive⟩,⟨3,4,.negative⟩], .rewrite 9 [⟨3,4,.negative⟩,⟨4,5,.negative⟩], .rewrite 1
    [⟨2,4,.positive⟩,⟨4,5,.negative⟩], .trim 5, .rewrite 0 [⟨2,3,.positive⟩,⟨3,4,.negative⟩], .rewrite 8
    [⟨2,3,.positive⟩,⟨3,4,.negative⟩]])⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 1, m 3, m 2, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 12, .exposeCycle 1],
    .fixed 6 [.cycle 0, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 8], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, p 0, m 1, p 0, p 2, m 1, m 1, p 3, p 2, m 4, m 3, p 5, m 4, p 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4608, 4612, 4616, 4620, 4624, 4628, 4632, 4636, 4704, 4708, 4712, 4716, 4720, 4724, 4728, 4732, 4736,
   4740, 4744, 4748, 4752, 4756, 4760, 4764, 4832, 4840, 4844, 4848, 4852, 4856, 4860, 4864, 4868, 4872,
   4876, 4880, 4884, 4888, 4892, 4960, 4964, 4968, 4972, 4976, 4980, 4984, 4988, 4992, 4996, 5000, 5004,
   5008, 5012, 5016, 5020, 5088, 5092, 5096, 5100, 5104, 5108, 5112, 5116, 5632, 5636, 5640, 5644, 5648,
   5652, 5656, 5660, 5728, 5736, 5740, 5744, 5748, 5752, 5756, 5760, 5764, 5768, 5772, 5776, 5780, 5784,
   5856, 5860, 5864, 5868, 5872, 5876, 5880, 5884, 5888, 5892, 5896, 5900, 5904, 5908, 5912, 5916, 5984,
   5988, 5992, 5996, 6000, 6004, 6008, 6012, 6016, 6020, 6024, 6032, 6036, 6040, 6044, 6112, 6116, 6120,
   6124, 6128, 6132, 6136, 6140, 10240, 10244, 10248, 10252, 10256, 10260, 10264, 10268, 10336, 10340,
   10344, 10348, 10352, 10356, 10360, 10364, 10368, 10372, 10376, 10380, 10384, 10388, 10392, 10396,
   10464, 10468, 10472, 10476, 10480, 10484, 10488, 10496, 10500, 10504, 10508, 10512, 10516, 10520,
   10524, 10592, 10596, 10600, 10604, 10608, 10612, 10616, 10620, 10624, 10628, 10632, 10636, 10640,
   10644, 10648, 10720, 10724, 10728, 10736, 10740, 10748, 11264, 11268, 11272, 11276, 11280, 11284,
   11288, 11292, 11360, 11364, 11368, 11372, 11376, 11380, 11384, 11392, 11396, 11400, 11404, 11408,
   11412, 11416, 11420, 11488, 11492, 11496, 11500, 11504, 11508, 11516, 11520, 11524, 11528, 11532,
   11536, 11540, 11544, 11616, 11620, 11624, 11632, 11636, 11644, 11648, 11652, 11656, 11660, 11664,
   11668, 11672, 11676, 11744, 11748, 11756, 11760, 11764, 11768, 11772]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order1
