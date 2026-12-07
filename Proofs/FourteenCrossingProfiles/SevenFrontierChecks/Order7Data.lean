import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order7

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, m 4, p 3, m 4, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, p 2, m 4, p 3, m 4, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, m 2, m 4, p 3, m 4, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, p 2, m 4, p 3, m 4, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, m 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, p 2, m 4, p 3, m 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 3, m 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 3, p 2, m 4, p 3, m 4, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 2, m 4, p 3, m 4, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, m 3, p 2, m 4, p 3, m 4, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 3, p 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 3, m 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 3, p 2, m 4, p 3, m 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, m 2, p 4, m 3, p 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, p 2, m 4, p 3, m 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, m 1, m 3, m 2, m 4, p 3, m 4, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, m 1, m 3, p 2, m 4, p 3, m 4, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, p 0, m 1, p 0, m 2, m 1, p 3, m 2, p 4, m 3, p 4, m 5, p 4, m 5],
  [p 0, p 0, m 1, p 0, m 2, m 1, p 3, p 2, m 4, p 3, m 4, p 5, m 4, p 5],
  [p 0, p 0, m 1, p 0, p 2, m 1, p 3, m 2, m 4, p 3, m 4, p 5, m 4, p 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4608, 4612, 4616, 4620, 4624, 4628, 4632, 4636, 4640, 4644, 4648, 4656, 4660, 4664, 4672, 4676, 4680,
   4684, 4688, 4692, 4696, 4704, 4708, 4712, 4716, 4720, 4724, 4732, 4736, 4740, 4744, 4748, 4752, 4756,
   4760, 4764, 4768, 4772, 4776, 4784, 4788, 4792, 4800, 4804, 4808, 4816, 4824, 4828, 4832, 4836, 4844,
   4852, 4856, 4860, 5376, 5380, 5384, 5388, 5392, 5396, 5400, 5404, 5408, 5412, 5416, 5420, 5424, 5432,
   5436, 5440, 5444, 5448, 5456, 5464, 5468, 5472, 5476, 5484, 5492, 5496, 5500, 5504, 5508, 5512, 5516,
   5520, 5524, 5528, 5532, 5536, 5544, 5548, 5552, 5556, 5560, 5564, 5568, 5576, 5580, 5584, 5588, 5592,
   5596, 5604, 5608, 5612, 5616, 5620, 5624, 5628, 10752, 10756, 10760, 10764, 10768, 10772, 10776,
   10780, 10784, 10788, 10792, 10796, 10800, 10804, 10808, 10812, 10816, 10820, 10824, 10828, 10832,
   10836, 10840, 10844, 10848, 10852, 10856, 10860, 10864, 10868, 10872, 10876, 10880, 10884, 10888,
   10892, 10896, 10900, 10904, 10908, 10912, 10916, 10920, 10924, 10928, 10936, 10940, 10944, 10948,
   10952, 10956, 10960, 10964, 10968, 10972, 10976, 10980, 10984, 10988, 10992, 10996, 11000, 11004,
   11520, 11524, 11528, 11532, 11536, 11540, 11544, 11548, 11552, 11556, 11560, 11564, 11568, 11572,
   11576, 11580, 11584, 11592, 11596, 11600, 11604, 11608, 11612, 11620, 11624, 11632, 11636, 11640,
   11648, 11652, 11656, 11660, 11664, 11668, 11672, 11676, 11680, 11684, 11688, 11692, 11696, 11700,
   11704, 11708, 11712, 11716, 11720, 11724, 11728, 11732, 11736, 11740, 11744, 11748, 11752, 11760,
   11764, 11768]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order7
