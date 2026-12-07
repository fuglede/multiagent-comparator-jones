import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order23

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 4, 5, 4, 3, 5, 4]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, p 4, p 5, m 4, p 3, p 5, m 4], .artin [.fixed 6 [.cycle 7, .braid 1 1 1],
    .fixed 6 [.cycle 5, .braid 0 0 7], .exchange 1 11 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle
    11, .cancel 0 2]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, m 3, m 2, p 4, p 5, m 4, p 3, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 3, .braid 0 0 0], .fixed 6 [.cycle 6, .exposeCycle 8],
    .fixed 6 [.cycle 7, .braid 0 0 1], .flype 3 2 3 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13,
    .cancel 0 0]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, m 3, p 2, p 4, p 5, m 4, p 3, p 5, m 4], .artin [.fixed 6 [.cycle 7, .braid 1 1 1],
    .fixed 6 [.cycle 5, .braid 0 0 7], .exchange 1 11 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle
    11, .cancel 0 2]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, m 2, p 4, p 5, m 4, m 3, p 5, p 4], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩, ⟨4,5,.positive⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩, ⟨3,4,.negative⟩, ⟨5,6,.positive⟩,
    ⟨4,5,.positive⟩] [.rewrite 3 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 3
    [⟨4,6,.negative⟩,⟨5,6,.positive⟩], .rewrite 2 [⟨5,6,.positive⟩,⟨3,4,.negative⟩], .rewrite 9
    [⟨5,6,.negative⟩,⟨4,5,.positive⟩], .flype 2 2 10 6, .rewrite 10 [⟨4,6,.positive⟩,⟨5,6,.positive⟩], .rewrite 1
    [], .rewrite 5 [⟨1,4,.positive⟩,⟨1,3,.negative⟩], .rewrite 2 [⟨5,6,.positive⟩,⟨2,3,.negative⟩], .rewrite 2
    [⟨3,6,.negative⟩,⟨4,6,.positive⟩], .rewrite 7 [⟨5,6,.positive⟩,⟨1,3,.negative⟩], .rewrite 2
    [⟨3,6,.negative⟩,⟨2,6,.negative⟩], .rewrite 9 [⟨1,6,.negative⟩,⟨1,3,.negative⟩], .trim 3, .rewrite 2
    [⟨0,1,.positive⟩,⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩,⟨3,4,.positive⟩], .rewrite 1
    [⟨0,1,.positive⟩,⟨3,4,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩,⟨1,4,.positive⟩], .rewrite 5
    [⟨0,1,.positive⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩,⟨3,5,.positive⟩], .rewrite 1
    [⟨0,1,.positive⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩,⟨1,5,.positive⟩], .trim 3, .rewrite 2
    [⟨1,4,.negative⟩,⟨1,3,.positive⟩], .rewrite 7 [⟨3,4,.negative⟩,⟨1,3,.positive⟩], .rewrite 7
    [⟨1,3,.negative⟩,⟨1,4,.positive⟩], .flype 2 2 6 3, .rewrite 6 [⟨3,4,.positive⟩,⟨1,3,.positive⟩], .rewrite 1
    []]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, m 4, p 5, m 4, p 3, p 5, p 4], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.positive⟩, ⟨4,5,.negative⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩, ⟨3,4,.positive⟩, ⟨5,6,.positive⟩,
    ⟨4,5,.positive⟩] [.rewrite 3 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 2
    [⟨4,6,.positive⟩,⟨4,5,.negative⟩], .rewrite 4 [⟨4,5,.positive⟩,⟨4,6,.positive⟩], .flype 9 2 3 5, .rewrite 0
    [⟨3,5,.positive⟩,⟨4,5,.positive⟩], .rewrite 1 [], .rewrite 9 [⟨3,4,.negative⟩,⟨3,5,.positive⟩], .trim 5]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, p 4, p 5, m 4, m 3, p 5, m 4], .artin [.fixed 6 [.cycle 7, .braid 1 1 1],
    .fixed 6 [.cycle 5, .braid 0 0 7], .exchange 1 11 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle
    11, .cancel 0 2]]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, p 4, p 5, m 4, p 3, p 5, m 4], .artin [.fixed 6 [.cycle 7, .braid 1 1 1],
    .fixed 6 [.cycle 5, .braid 0 0 7], .exchange 1 11 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle
    11, .cancel 0 2]]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, p 4, p 5, m 4, p 3, p 5, m 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 4, m 5, p 4, m 3, m 5, m 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 4, m 5, p 4, m 3, m 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 4, p 5, m 4, p 3, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 4, p 5, m 4, m 3, p 5, m 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 4, p 5, m 4, m 3, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, m 4, p 5, m 4, p 3, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, p 4, p 5, m 4, m 3, p 5, m 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, m 4, p 5, m 4, m 3, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [1034, 1050, 1066, 1082, 1098, 1114, 1130, 1146, 1162, 1178, 1194, 1210, 1226, 1258, 1274, 1290, 1322,
   1338, 1370, 1386, 1402, 1434, 1450, 1466, 1482, 1498, 1514, 1530, 3082, 3098, 3114, 3130, 3162, 3178,
   3194, 3210, 3242, 3258, 3274, 3290, 3306, 3322, 3354, 3370, 3386, 3402, 3418, 3434, 3450, 3466, 3482,
   3498, 3514, 3530, 3546, 3562, 3578, 4618, 4634, 4650, 4666, 4682, 4698, 4714, 4730, 4746, 4762, 4778,
   4794, 4810, 4826, 4842, 4858, 4874, 4890, 4906, 4922, 4938, 4954, 4970, 4986, 5002, 5018, 5034, 5050,
   5066, 5082, 5098, 5114, 6666, 6682, 6698, 6714, 6730, 6746, 6762, 6778, 6794, 6810, 6826, 6842, 6858,
   6874, 6890, 6906, 6922, 6938, 6954, 6970, 7002, 7018, 7034, 7050, 7066, 7082, 7098, 7114, 7130, 7146,
   7162, 9226, 9242, 9258, 9290, 9322, 9338, 9354, 9370, 9402, 9434, 9450, 9466, 9482, 9498, 9514, 9530,
   9546, 9562, 9578, 9594, 9610, 9626, 9642, 9658, 9674, 9690, 9706, 9722, 11274, 11306, 11322, 11354,
   11370, 11386, 11418, 11434, 11450, 11466, 11482, 11498, 11514, 11530, 11546, 11562, 11578, 11594,
   11610, 11626, 11642, 11658, 11674, 11690, 11706, 11722, 11738, 11754, 11770, 12810, 12826, 12842,
   12858, 12874, 12890, 12906, 12922, 12938, 12954, 12970, 12986, 13002, 13018, 13034, 13050, 13066,
   13082, 13098, 13114, 13130, 13146, 13162, 13178, 13194, 13210, 13226, 13242, 13258, 13274, 13290,
   13306, 14858, 14874, 14890, 14906, 14922, 14938, 14954, 14970, 14986, 15002, 15018, 15034, 15050,
   15066, 15082, 15098, 15114, 15130, 15146, 15162, 15194, 15210, 15226, 15242, 15258, 15274, 15290,
   15306, 15322, 15338, 15354]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order23
