import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order9

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 2, 1, 1, 1, 3, 2, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, p 2, m 1, m 1, m 1, m 3, p 2, m 4, p 3, p 5, m 4, p 5], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩,
    ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨4,5,.negative⟩, ⟨3,4,.positive⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩,
    ⟨5,6,.positive⟩] [.rewrite 7 [⟨2,3,.positive⟩,⟨2,4,.negative⟩], .rewrite 1 [⟨2,5,.negative⟩,⟨2,4,.negative⟩],
    .rewrite 3 [⟨4,6,.negative⟩,⟨5,6,.positive⟩], .rewrite 13 [⟨4,6,.negative⟩,⟨3,6,.positive⟩], .rewrite 13
    [⟨2,6,.negative⟩,⟨2,4,.negative⟩], .trim 4, .rewrite 0 [⟨3,4,.positive⟩,⟨3,5,.positive⟩], .rewrite 1
    [⟨4,5,.positive⟩,⟨3,4,.positive⟩], .rewrite 11 [⟨3,4,.positive⟩,⟨2,5,.negative⟩], .rewrite 1
    [⟨4,5,.positive⟩,⟨2,4,.negative⟩], .trim 5, .rewrite 0 [⟨3,4,.positive⟩,⟨2,3,.negative⟩], .rewrite 9
    [⟨3,4,.negative⟩,⟨2,3,.positive⟩]]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, m 1, p 0, p 2, m 1, m 1, m 1, p 3, p 2, m 4, m 3, p 5, m 4, p 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4610, 4618, 4722, 4730, 4738, 4746, 4858, 4866, 4874, 4978, 4986, 4994, 5002, 5106, 5114, 5634, 5642,
   5754, 5762, 5770, 5874, 5882, 5890, 5898, 6002, 6010, 6018, 6026, 6130, 6138, 10242, 10250, 10354,
   10362, 10370, 10378, 10482, 10490, 10498, 10506, 10610, 10618, 10626, 10634, 10738, 10746, 11266,
   11274, 11378, 11386, 11394, 11402, 11506, 11514, 11522, 11530, 11634, 11642, 11650, 11658, 11762,
   11770]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order9
