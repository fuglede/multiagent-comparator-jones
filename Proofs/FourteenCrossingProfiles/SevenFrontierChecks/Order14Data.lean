import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order14

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 3, 2, 1, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := []

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4746, 4762, 4778, 4794, 4938, 4954, 4970, 4986, 5770, 5786, 5802, 5818, 5962, 5978, 5994, 6010, 10378,
   10394, 10410, 10426, 10570, 10586, 10602, 10618, 11402, 11418, 11434, 11450, 11594, 11610, 11626,
   11642]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order14
