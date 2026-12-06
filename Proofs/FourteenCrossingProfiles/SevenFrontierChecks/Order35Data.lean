import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order35

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 3, 5, 4, 5]

def replays : List SevenShortening := []

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4434, 4442, 4530, 4538, 5970, 5978, 6066, 6074, 10322, 10330, 10418, 10426, 11858, 11866, 11954,
   11962]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order35
