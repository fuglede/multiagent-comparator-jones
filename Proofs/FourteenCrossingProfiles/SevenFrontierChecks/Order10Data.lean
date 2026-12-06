import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order10

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 1, 3, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := []

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4618, 4634, 4714, 4730, 4746, 4762, 4842, 4858, 4874, 4890, 4970, 4986, 5002, 5018, 5098, 5114, 5642,
   5658, 5738, 5754, 5770, 5786, 5866, 5882, 5898, 5914, 5994, 6010, 6026, 6042, 6122, 6138, 10250,
   10266, 10346, 10362, 10378, 10394, 10474, 10490, 10506, 10522, 10602, 10618, 10634, 10650, 10730,
   10746, 11274, 11290, 11370, 11386, 11402, 11418, 11498, 11514, 11530, 11546, 11626, 11642, 11658,
   11674, 11754, 11770]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order10
