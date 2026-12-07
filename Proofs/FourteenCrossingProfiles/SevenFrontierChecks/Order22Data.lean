import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order22

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 3, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, p 3, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pendingSigning : BraidWord 6 :=
  [p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, p 3, m 4, p 3, p 5, m 4, p 5]

def pending : List (BraidWord 6) := [pendingSigning]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4746, 4762, 4794, 4938, 4954, 4970, 4986, 5786, 5802, 5818, 5962, 5978, 5994, 6010, 10378, 10394,
   10410, 10426, 10570, 10586, 10602, 10618, 11402, 11418, 11434, 11450, 11594, 11610, 11626, 11642]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order22
