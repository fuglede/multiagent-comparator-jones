import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order21

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 4, m 3, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4362, 4378, 4394, 4410, 4426, 4442, 4458, 4474, 4490, 4506, 4522, 4538, 4554, 4570, 4586, 4602, 5898,
   5914, 5930, 5946, 5962, 5978, 5994, 6010, 6026, 6042, 6058, 6074, 6090, 6106, 6122, 6138, 10250,
   10266, 10282, 10298, 10314, 10330, 10346, 10362, 10378, 10394, 10410, 10426, 10442, 10458, 10474,
   10490, 11786, 11802, 11818, 11834, 11866, 11882, 11898, 11914, 11930, 11946, 11962, 11978, 11994,
   12010, 12026]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order21
