import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order4

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, m 4, p 3, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, p 2, m 4, p 3, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, m 2, m 4, p 3, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, p 2, m 4, p 3, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, m 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 3, m 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 3, p 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 3, m 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, m 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 6 6 6], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4352, 4356, 4360, 4364, 4368, 4372, 4376, 4380, 4384, 4388, 4392, 4396, 4400, 4404, 4408, 4412, 4416,
   4420, 4424, 4428, 4432, 4436, 4440, 4444, 4448, 4452, 4456, 4464, 4468, 4472, 4480, 4484, 4488, 4492,
   4496, 4500, 4504, 4508, 4512, 4516, 4520, 4524, 4528, 4532, 4536, 4540, 4544, 4548, 4552, 4556, 4560,
   4564, 4568, 4572, 4576, 4580, 4584, 4592, 4596, 4600, 5888, 5892, 5896, 5900, 5904, 5908, 5912, 5916,
   5920, 5924, 5928, 5932, 5936, 5940, 5944, 5948, 5952, 5956, 5960, 5964, 5968, 5972, 5976, 5980, 5984,
   5988, 5992, 5996, 6000, 6004, 6008, 6012, 6016, 6020, 6024, 6028, 6032, 6036, 6040, 6044, 6048, 6052,
   6056, 6060, 6064, 6068, 6072, 6076, 6080, 6084, 6088, 6092, 6096, 6100, 6104, 6108, 6112, 6116, 6120,
   6124, 6128, 6132, 6136, 6140, 10240, 10244, 10248, 10252, 10256, 10260, 10264, 10268, 10272, 10276,
   10280, 10284, 10288, 10292, 10296, 10300, 10304, 10308, 10312, 10316, 10320, 10324, 10328, 10332,
   10336, 10340, 10344, 10348, 10352, 10356, 10360, 10364, 10368, 10372, 10376, 10380, 10384, 10388,
   10392, 10396, 10400, 10404, 10408, 10412, 10416, 10420, 10424, 10428, 10432, 10436, 10440, 10444,
   10448, 10452, 10456, 10460, 10464, 10468, 10472, 10476, 10480, 10484, 10488, 10492, 11776, 11780,
   11784, 11788, 11792, 11796, 11800, 11804, 11808, 11812, 11816, 11824, 11828, 11832, 11840, 11844,
   11848, 11852, 11856, 11860, 11864, 11872, 11876, 11880, 11884, 11888, 11892, 11900, 11904, 11908,
   11912, 11916, 11920, 11924, 11928, 11932, 11936, 11940, 11944, 11952, 11956, 11960, 11968, 11972,
   11976, 11984, 11992, 11996, 12000, 12004, 12012, 12020, 12024, 12028]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order4
