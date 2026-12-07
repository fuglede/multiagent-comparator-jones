import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order28

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 2, 1, 2, 2, 3, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, p 2, m 3, m 2, m 4, m 3, p 5, m 4, p 5], .reverse (.band false [] [⟨5,6,.positive⟩,
    ⟨4,5,.negative⟩, ⟨5,6,.positive⟩, ⟨3,4,.negative⟩, ⟨4,5,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.positive⟩] [.rewrite 5 [⟨2,4,.negative⟩,⟨2,3,.negative⟩], .rewrite 1 [], .rewrite 9
    [⟨3,5,.negative⟩,⟨3,4,.negative⟩], .rewrite 1 [⟨2,4,.negative⟩,⟨2,3,.negative⟩], .rewrite 1 [], .rewrite 5
    [⟨4,6,.negative⟩,⟨5,6,.positive⟩], .rewrite 9 [⟨4,6,.negative⟩,⟨0,1,.positive⟩], .rewrite 9
    [⟨4,6,.negative⟩,⟨1,2,.negative⟩], .rewrite 9 [⟨4,6,.negative⟩,⟨0,1,.positive⟩], .rewrite 9
    [⟨4,6,.negative⟩,⟨2,3,.positive⟩], .rewrite 9 [⟨4,6,.negative⟩,⟨1,2,.negative⟩], .rewrite 9
    [⟨2,6,.negative⟩,⟨2,4,.negative⟩], .trim 4, .rewrite 0 [⟨1,3,.positive⟩,⟨1,2,.negative⟩], .rewrite 7
    [⟨2,5,.negative⟩,⟨3,4,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩,⟨1,4,.negative⟩], .trim 3])⟩
]

def pending : List (BraidWord 6) := []

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4626, 4754, 4882, 5010, 5650, 5778, 5906, 10258, 10386, 10514, 10642, 11282, 11410, 11538, 11666]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order28
