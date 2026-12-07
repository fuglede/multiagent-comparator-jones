import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order16

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 2, 3, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := []

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4650, 4698, 4778, 4826, 4906, 4954, 5034, 5082, 5674, 5722, 5802, 5850, 5930, 5978, 6058, 6106, 10282,
   10330, 10410, 10458, 10538, 10586, 10666, 10714, 11306, 11354, 11434, 11482, 11562, 11610, 11690,
   11738]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order16
