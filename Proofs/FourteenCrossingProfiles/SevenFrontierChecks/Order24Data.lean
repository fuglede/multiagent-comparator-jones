import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order24

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 5, 4, 5, 4]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, m 4, p 3, p 5, m 4, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 4, .braid 0 0 0], .flype
    13 2 3 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13, .cancel 0 0]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, m 3, m 2, p 4, p 3, p 5, m 4, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 4, .braid 0 0 0], .flype
    13 2 3 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13, .cancel 0 0]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, m 3, p 2, m 4, p 3, p 5, m 4, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 4, .braid 0 0 0], .flype
    13 2 3 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13, .cancel 0 0]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, m 2, p 4, m 3, p 5, m 4, p 5, p 4], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩, ⟨4,5,.positive⟩, ⟨3,4,.negative⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩, ⟨5,6,.positive⟩,
    ⟨4,5,.positive⟩] [.rewrite 3 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 5
    [⟨4,6,.positive⟩,⟨4,5,.negative⟩], .rewrite 1 [], .rewrite 3 [⟨1,4,.positive⟩,⟨1,3,.negative⟩], .rewrite 3
    [⟨3,5,.negative⟩,⟨4,5,.positive⟩], .rewrite 9 [⟨3,5,.negative⟩,⟨2,5,.negative⟩], .rewrite 9
    [⟨1,5,.negative⟩,⟨1,3,.negative⟩], .trim 3, .rewrite 0 [⟨3,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 3
    [⟨0,1,.positive⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩,⟨3,5,.positive⟩], .rewrite 1
    [⟨0,1,.positive⟩,⟨3,5,.positive⟩], .rewrite 2 [⟨3,4,.negative⟩,⟨1,3,.positive⟩], .rewrite 8
    [⟨3,4,.negative⟩,⟨4,5,.positive⟩]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, m 4, m 3, p 5, m 4, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 4, .braid 0 0 0], .flype
    13 2 3 false, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13, .cancel 0 0]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, p 4, p 3, p 5, m 4, p 5, m 4], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.positive⟩, ⟨4,5,.positive⟩, ⟨3,4,.positive⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩, ⟨5,6,.positive⟩,
    ⟨4,5,.negative⟩] [.rewrite 3 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 2
    [⟨3,5,.positive⟩,⟨4,5,.positive⟩], .rewrite 2 [⟨4,6,.negative⟩,⟨5,6,.positive⟩], .rewrite 11
    [⟨5,6,.negative⟩,⟨4,5,.positive⟩], .flype 2 2 10 6, .rewrite 10 [⟨4,6,.positive⟩,⟨5,6,.positive⟩], .rewrite 1
    [], .rewrite 5 [⟨2,4,.positive⟩,⟨3,4,.positive⟩], .rewrite 1 [⟨3,5,.positive⟩,⟨4,5,.positive⟩], .rewrite 3
    [⟨4,5,.negative⟩,⟨5,6,.positive⟩], .rewrite 9 [⟨4,6,.negative⟩,⟨5,6,.positive⟩], .rewrite 9
    [⟨5,6,.negative⟩,⟨4,5,.positive⟩], .flype 2 2 8 6, .rewrite 8 [⟨4,6,.positive⟩,⟨5,6,.positive⟩], .rewrite 1 [],
    .rewrite 7 [⟨0,1,.positive⟩,⟨4,6,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩,⟨4,6,.positive⟩], .rewrite 1
    [⟨0,1,.positive⟩,⟨4,6,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩,⟨4,6,.positive⟩], .rewrite 1
    [⟨2,4,.positive⟩,⟨2,6,.positive⟩], .trim 4, .rewrite 0 [⟨3,4,.positive⟩,⟨2,5,.positive⟩], .rewrite 1
    [⟨2,4,.positive⟩,⟨2,5,.positive⟩], .trim 5]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, m 4, p 3, p 5, m 4, p 5, p 4], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩, ⟨4,5,.negative⟩, ⟨3,4,.positive⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩, ⟨5,6,.positive⟩,
    ⟨4,5,.positive⟩] [.rewrite 11 [⟨4,6,.positive⟩,⟨4,5,.negative⟩], .rewrite 1 [], .rewrite 8
    [⟨3,4,.positive⟩,⟨3,5,.negative⟩], .rewrite 1 [⟨3,6,.positive⟩,⟨3,5,.negative⟩], .trim 5, .rewrite 9
    [⟨4,5,.positive⟩,⟨3,4,.positive⟩]]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, m 4, p 3, p 5, m 4, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 4, m 3, m 5, p 4, m 5, m 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 4, m 3, p 5, m 4, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 4, m 3, m 5, p 4, m 5, m 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 4, m 3, p 5, m 4, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 4, p 3, p 5, m 4, p 5, m 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, m 4, m 3, p 5, m 4, p 5, p 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, p 4, p 3, p 5, m 4, p 5, m 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, p 4, m 3, p 5, m 4, p 5, m 4], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [2058, 2074, 2090, 2106, 2122, 2138, 2154, 2170, 2186, 2202, 2218, 2234, 2250, 2282, 2298, 2314, 2330,
   2346, 2378, 2410, 2426, 2442, 2458, 2490, 2522, 2538, 2554, 2570, 2586, 2602, 2618, 2650, 2666, 2682,
   2698, 2730, 2746, 2762, 2778, 2794, 2810, 2826, 2858, 2874, 2906, 2922, 2938, 2970, 2986, 3002, 3018,
   3034, 3050, 3066, 5130, 5146, 5162, 5178, 5194, 5210, 5226, 5242, 5258, 5274, 5290, 5306, 5322, 5338,
   5354, 5370, 5386, 5402, 5418, 5434, 5450, 5466, 5482, 5498, 5514, 5530, 5546, 5562, 5578, 5594, 5610,
   5626, 5642, 5658, 5674, 5690, 5706, 5722, 5738, 5754, 5770, 5786, 5802, 5818, 5834, 5850, 5866, 5882,
   5898, 5914, 5930, 5946, 5962, 5978, 5994, 6010, 6026, 6042, 6058, 6074, 6090, 6106, 6122, 6138, 10250,
   10282, 10298, 10330, 10346, 10362, 10394, 10410, 10426, 10442, 10458, 10474, 10490, 10506, 10522,
   10538, 10554, 10570, 10586, 10602, 10618, 10634, 10650, 10666, 10682, 10698, 10714, 10730, 10746,
   10778, 10794, 10810, 10826, 10842, 10858, 10874, 10890, 10906, 10922, 10938, 10954, 10970, 10986,
   11002, 11018, 11034, 11050, 11066, 11082, 11098, 11114, 11130, 11146, 11162, 11178, 11194, 11210,
   11226, 11242, 11258, 13322, 13338, 13354, 13370, 13386, 13402, 13418, 13434, 13450, 13466, 13482,
   13498, 13514, 13530, 13546, 13562, 13578, 13594, 13610, 13626, 13642, 13658, 13674, 13690, 13706,
   13722, 13738, 13754, 13770, 13786, 13802, 13818, 13834, 13850, 13866, 13882, 13914, 13930, 13946,
   13962, 13978, 13994, 14010, 14026, 14042, 14058, 14074, 14090, 14106, 14122, 14138, 14170, 14186,
   14202, 14218, 14234, 14250, 14266, 14282, 14298, 14314, 14330]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order24
