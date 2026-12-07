import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order3

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 3, 5]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, p 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 2, m 4, p 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, p 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, p 3, p 2, m 4, p 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, m 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, p 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, p 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, p 3, m 2, m 4, p 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, p 3, p 2, m 4, m 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, m 3, p 2, p 4, m 3, m 5, p 4, p 3, m 5], .band false [] [⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨4,5,.positive⟩, ⟨3,4,.negative⟩, ⟨5,6,.negative⟩, ⟨4,5,.positive⟩, ⟨3,4,.positive⟩,
    ⟨5,6,.negative⟩] [.rewrite 9 [⟨5,6,.negative⟩,⟨3,4,.negative⟩], .rewrite 1 [⟨3,5,.positive⟩,⟨3,4,.negative⟩],
    .rewrite 1 [], .rewrite 7 [⟨2,3,.positive⟩,⟨2,4,.negative⟩], .rewrite 1 [⟨2,5,.positive⟩,⟨2,4,.negative⟩],
    .trim 4, .rewrite 9 [⟨3,4,.positive⟩,⟨2,3,.positive⟩]]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, p 3, p 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 9, .exposeCycle
    5], .fixed 6 [.cycle 13, .exposeCycle 2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 11, .braid 1 1
    1], .fixed 6 [.cycle 2, .exposeCycle 4], .fixed 6 [.cycle 11, .exposeCycle 4], .fixed 6 [.cycle 2, .exposeCycle
    2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 1, .braid 0 0 8], .trim 1 false]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 3, p 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, p 3, m 2, m 4, p 3, p 5, m 4, m 3, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, p 3, p 2, m 4, m 3, p 5, m 4, m 3, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, m 3, m 2, p 4, m 3, m 5, p 4, p 3, m 5], .band false [] [⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.negative⟩, ⟨4,5,.positive⟩, ⟨3,4,.negative⟩, ⟨5,6,.negative⟩, ⟨4,5,.positive⟩, ⟨3,4,.positive⟩,
    ⟨5,6,.negative⟩] [.rewrite 9 [⟨5,6,.negative⟩,⟨3,4,.negative⟩], .rewrite 1 [⟨3,5,.positive⟩,⟨3,4,.negative⟩],
    .rewrite 1 [], .rewrite 8 [⟨4,5,.positive⟩,⟨2,3,.negative⟩], .rewrite 11 [⟨3,5,.positive⟩,⟨3,4,.negative⟩],
    .trim 4]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, p 3, m 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 9, .exposeCycle
    5], .fixed 6 [.cycle 13, .exposeCycle 2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 11, .braid 1 1
    1], .fixed 6 [.cycle 2, .exposeCycle 4], .fixed 6 [.cycle 11, .exposeCycle 4], .fixed 6 [.cycle 2, .exposeCycle
    2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 1, .braid 0 0 8], .trim 1 false]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, p 3, m 2, m 4, m 3, p 5, m 4, m 3, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 3, m 2, m 4, p 3, p 5, m 4, p 3, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 3, p 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, p 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, p 3, p 2, m 4, p 3, p 5, m 4, m 3, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, p 1, m 3, p 2, m 4, p 3, p 5, m 4, m 3, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 3, .exposeCycle 1], .fixed 6 [.cycle 0, .exposeCycle 2], .fixed 6
    [.cycle 1, .braid 0 0 6], .fixed 6 [.cycle 11, .braid 0 0 1], .fixed 6 [.cycle 10, .cancel 0 3]]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, p 1, p 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 9, .exposeCycle
    5], .fixed 6 [.cycle 13, .exposeCycle 2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 11, .braid 1 1
    1], .fixed 6 [.cycle 2, .exposeCycle 4], .fixed 6 [.cycle 11, .exposeCycle 4], .fixed 6 [.cycle 2, .exposeCycle
    2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 1, .braid 0 0 8], .trim 1 false]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 3, p 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, p 3, m 2, m 4, p 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, p 3, p 2, m 4, m 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 1, m 3, m 2, m 4, p 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 1, m 3, p 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, p 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, p 3, m 2, m 4, p 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, p 3, p 2, m 4, m 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, p 1, m 3, p 2, m 4, m 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, m 1, m 3, m 2, p 4, p 3, m 5, p 4, m 3, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, m 1, p 3, m 2, m 4, m 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, p 1, m 3, m 2, m 4, m 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, p 0, m 1, p 0, m 2, m 1, m 3, m 2, p 4, p 3, m 5, p 4, p 3, m 5],
  [p 0, p 0, m 1, p 0, p 2, m 1, p 3, p 2, p 4, m 3, m 5, p 4, m 3, m 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [2304, 2308, 2312, 2316, 2320, 2324, 2328, 2332, 2336, 2340, 2344, 2348, 2352, 2356, 2360, 2364, 2368,
   2372, 2376, 2380, 2384, 2388, 2392, 2396, 2400, 2404, 2408, 2412, 2416, 2420, 2424, 2428, 2432, 2436,
   2440, 2444, 2448, 2452, 2456, 2460, 2464, 2468, 2472, 2476, 2480, 2484, 2488, 2492, 2496, 2500, 2504,
   2508, 2512, 2516, 2520, 2528, 2532, 2536, 2540, 2544, 2548, 2556, 2816, 2820, 2824, 2828, 2832, 2836,
   2840, 2844, 2848, 2852, 2856, 2864, 2868, 2872, 2880, 2884, 2888, 2892, 2896, 2900, 2904, 2912, 2916,
   2920, 2924, 2928, 2932, 2940, 2944, 2948, 2952, 2956, 2960, 2964, 2976, 2980, 2984, 2992, 2996, 3008,
   3012, 3016, 3024, 3032, 3036, 3040, 3044, 3052, 3060, 3064, 3068, 6400, 6404, 6408, 6412, 6416, 6420,
   6424, 6432, 6436, 6440, 6444, 6448, 6452, 6460, 6464, 6468, 6472, 6476, 6480, 6484, 6492, 6496, 6500,
   6504, 6508, 6512, 6516, 6520, 6524, 6528, 6532, 6536, 6544, 6552, 6556, 6560, 6564, 6572, 6580, 6584,
   6588, 6592, 6596, 6604, 6608, 6612, 6616, 6620, 6624, 6628, 6632, 6636, 6640, 6644, 6648, 6652, 6912,
   6916, 6920, 6928, 6936, 6940, 6944, 6948, 6956, 6964, 6968, 6972, 6976, 6980, 6984, 6988, 6996, 7000,
   7004, 7008, 7012, 7016, 7020, 7024, 7028, 7032, 7036, 7040, 7048, 7052, 7056, 7060, 7064, 7068, 7076,
   7080, 7084, 7088, 7092, 7096, 7100, 7108, 7112, 7116, 7120, 7124, 7128, 7132, 7136, 7140, 7144, 7148,
   7152, 7156, 7160, 7164, 9216, 9220, 9224, 9228, 9232, 9236, 9240, 9244, 9248, 9252, 9256, 9260, 9264,
   9268, 9272, 9276, 9280, 9284, 9288, 9292, 9296, 9300, 9304, 9308, 9312, 9316, 9320, 9324, 9328, 9332,
   9336, 9340, 9344, 9348, 9352, 9356, 9360, 9364, 9368, 9372, 9376, 9380, 9384, 9388, 9392, 9396, 9400,
   9404, 9408, 9412, 9416, 9420, 9424, 9428, 9432, 9436, 9440, 9444, 9448, 9452, 9456, 9464, 9468, 9728,
   9732, 9736, 9740, 9744, 9748, 9752, 9756, 9760, 9764, 9768, 9772, 9776, 9780, 9784, 9788, 9792, 9796,
   9800, 9804, 9808, 9812, 9816, 9820, 9824, 9828, 9832, 9836, 9840, 9848, 9852, 9856, 9860, 9864, 9868,
   9872, 9876, 9880, 9884, 9888, 9892, 9896, 9900, 9904, 9908, 9912, 9916, 9920, 9924, 9928, 9932, 9936,
   9940, 9944, 9948, 9952, 9960, 9964, 9968, 9972, 9976, 9980, 13312, 13316, 13320, 13324, 13328, 13332,
   13336, 13340, 13344, 13348, 13352, 13356, 13360, 13368, 13372, 13376, 13380, 13392, 13400, 13404,
   13408, 13412, 13428, 13432, 13440, 13444, 13448, 13452, 13456, 13460, 13464, 13468, 13472, 13480,
   13484, 13488, 13492, 13496, 13500, 13504, 13512, 13516, 13520, 13524, 13528, 13532, 13540, 13544,
   13552, 13556, 13560, 13824, 13828, 13832, 13836, 13840, 13844, 13848, 13852, 13856, 13864, 13868,
   13872, 13876, 13880, 13884, 13888, 13892, 13896, 13900, 13904, 13908, 13912, 13916, 13920, 13924,
   13928, 13932, 13936, 13940, 13944, 13948, 13952, 13956, 13960, 13964, 13968, 13972, 13976, 13980,
   13984, 13988, 13992, 13996, 14000, 14004, 14008, 14012, 14016, 14020, 14024, 14028, 14032, 14036,
   14040, 14044, 14048, 14052, 14056, 14060, 14064, 14068, 14072, 14076]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order3
