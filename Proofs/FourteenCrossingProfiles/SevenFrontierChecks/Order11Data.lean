import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order11

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 1, 2, 1, 3, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, m 1, p 2, p 1, p 3, p 2, m 4, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 4, .braid 0 0 0],
    .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9],
    .trim 1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4666, 4698, 4730, 4762, 4794, 4826, 4858, 4890, 4922, 4954, 4986, 5018, 5050, 5082, 5114, 5658, 5690,
   5722, 5754, 5786, 5818, 5850, 5882, 5914, 5946, 5978, 6010, 6042, 6074, 6106, 6138, 10266, 10298,
   10330, 10362, 10394, 10426, 10458, 10490, 10522, 10554, 10586, 10618, 10650, 10682, 10714, 10746,
   11290, 11322, 11354, 11386, 11418, 11450, 11482, 11514, 11546, 11578, 11610, 11642, 11674, 11706,
   11738, 11770]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order11
