import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order6

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 4, 5, 4, 3, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, p 4, m 5, m 4, p 3, m 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, p 2, p 4, m 5, m 4, p 3, m 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, m 2, p 4, m 5, m 4, p 3, m 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, p 2, p 4, m 5, m 4, p 3, m 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, m 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, p 2, m 4, p 5, m 4, p 3, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 3, m 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 3, p 2, m 4, p 5, m 4, p 3, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 2, m 4, p 5, m 4, p 3, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, m 3, p 2, p 4, m 5, m 4, p 3, m 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 3, p 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 3, m 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 3, p 2, m 4, p 5, m 4, p 3, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, m 2, m 4, p 5, p 4, m 3, p 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, p 2, m 4, p 5, m 4, p 3, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, m 1, m 3, m 2, m 4, p 5, m 4, p 3, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, m 1, m 3, p 2, p 4, m 5, m 4, p 3, m 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, p 0, m 1, p 0, m 2, m 1, p 3, m 2, p 4, m 5, p 4, m 3, p 4, m 5],
  [p 0, p 0, m 1, p 0, m 2, m 1, p 3, p 2, m 4, p 5, m 4, p 3, m 4, p 5],
  [p 0, p 0, m 1, p 0, p 2, m 1, p 3, m 2, m 4, p 5, m 4, p 3, m 4, p 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [2304, 2308, 2312, 2316, 2320, 2324, 2328, 2332, 2336, 2340, 2344, 2352, 2356, 2360, 2368, 2372, 2376,
   2380, 2384, 2388, 2392, 2400, 2404, 2408, 2412, 2416, 2420, 2428, 2432, 2436, 2440, 2444, 2448, 2452,
   2456, 2460, 2464, 2468, 2472, 2480, 2484, 2488, 2496, 2500, 2504, 2512, 2520, 2524, 2528, 2532, 2540,
   2548, 2552, 2556, 5376, 5380, 5384, 5388, 5392, 5396, 5400, 5404, 5408, 5412, 5416, 5420, 5424, 5432,
   5436, 5440, 5444, 5448, 5456, 5464, 5468, 5472, 5476, 5484, 5492, 5496, 5500, 5504, 5508, 5512, 5516,
   5520, 5524, 5528, 5532, 5536, 5544, 5548, 5552, 5556, 5560, 5564, 5568, 5576, 5580, 5584, 5588, 5592,
   5596, 5604, 5608, 5612, 5616, 5620, 5624, 5628, 10752, 10756, 10760, 10764, 10768, 10772, 10776,
   10780, 10784, 10788, 10792, 10796, 10800, 10804, 10808, 10812, 10816, 10820, 10824, 10828, 10832,
   10836, 10840, 10844, 10848, 10852, 10856, 10860, 10864, 10868, 10872, 10876, 10880, 10884, 10888,
   10892, 10896, 10900, 10904, 10908, 10912, 10916, 10920, 10924, 10928, 10936, 10940, 10944, 10948,
   10952, 10956, 10960, 10964, 10968, 10972, 10976, 10980, 10984, 10988, 10992, 10996, 11000, 11004,
   13824, 13828, 13832, 13836, 13840, 13844, 13848, 13852, 13856, 13860, 13864, 13868, 13872, 13876,
   13880, 13884, 13888, 13896, 13900, 13904, 13908, 13912, 13916, 13924, 13928, 13936, 13940, 13944,
   13952, 13956, 13960, 13964, 13968, 13972, 13976, 13980, 13984, 13988, 13992, 13996, 14000, 14004,
   14008, 14012, 14016, 14020, 14024, 14028, 14032, 14036, 14040, 14044, 14048, 14052, 14056, 14064,
   14068, 14072]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order6
