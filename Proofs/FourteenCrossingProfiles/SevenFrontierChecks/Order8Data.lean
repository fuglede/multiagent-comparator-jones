import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order8

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 1, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 11, .exposeCycle 1], .fixed 6 [.cycle 0, .exposeCycle 2],
    .fixed 6 [.cycle 1, .braid 0 0 1], .fixed 6 [.cycle 11, .braid 0 0 1], .fixed 6 [.cycle 2, .braid 1 1 8], .trim
    1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4890, 4906, 4922, 4938, 4954, 4970, 4986, 5002, 5018, 5034, 5050, 5066, 5082, 5098, 5114, 5898, 5914,
   5930, 5946, 5962, 5978, 5994, 6010, 6026, 6042, 6058, 6074, 6090, 6106, 6122, 6138, 10506, 10522,
   10538, 10554, 10570, 10586, 10602, 10618, 10634, 10650, 10666, 10682, 10698, 10714, 10730, 10746,
   11530, 11546, 11562, 11578, 11594, 11610, 11626, 11642, 11658, 11674, 11690, 11706, 11722, 11738,
   11754, 11770]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order8
