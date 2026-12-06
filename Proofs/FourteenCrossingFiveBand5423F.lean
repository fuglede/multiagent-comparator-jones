import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[5,4,2,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases5423F : List Case := [
  ⟨[p 0, p 0, p 0, m 1, m 0, m 0, p 1, p 1, m 2, p 1, m 3, m 3, p 2, m 3], [p 1, p 3, p 2, m 3],
    [⟨2,4,.negative⟩, ⟨0,2,.negative⟩, ⟨0,4,.negative⟩, ⟨0,2,.positive⟩, ⟨0,2,.positive⟩,
    ⟨2,3,.negative⟩, ⟨1,4,.negative⟩, ⟨1,3,.positive⟩, ⟨3,4,.positive⟩, ⟨1,4,.positive⟩], [.rewrite
    6 [⟨3,4,.positive⟩, ⟨1,4,.negative⟩], .rewrite 6 [⟨2,4,.positive⟩, ⟨0,4,.negative⟩], .rewrite 1
    [⟨2,4,.positive⟩, ⟨0,4,.negative⟩], .rewrite 8 [⟨0,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨0,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 2 [⟨2,3,.negative⟩, ⟨0,4,.negative⟩], .rewrite 9
    [⟨2,3,.negative⟩, ⟨0,3,.negative⟩], .rewrite 9 [⟨2,3,.negative⟩, ⟨0,4,.positive⟩], .rewrite 9
    [⟨2,3,.negative⟩, ⟨0,4,.positive⟩], .rewrite 9 [⟨2,3,.negative⟩, ⟨3,4,.negative⟩], .trim 2,
    .rewrite 6 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .turn 3 0]⟩,
  ⟨[p 0, p 0, p 0, m 1, m 0, m 0, m 1, m 1, p 2, m 1, p 3, m 2, p 3, p 3], [p 2, p 1, m 2, p 2, p 3,
    p 3, p 3],
    [⟨0,1,.negative⟩, ⟨0,3,.negative⟩, ⟨1,3,.negative⟩, ⟨0,3,.positive⟩, ⟨2,3,.positive⟩,
    ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,4,.negative⟩], [.rewrite 2 [⟨0,1,.positive⟩,
    ⟨1,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 5 [⟨2,3,.positive⟩,
    ⟨0,1,.positive⟩], .rewrite 7 [⟨2,3,.positive⟩, ⟨0,2,.negative⟩], .rewrite 3 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩,
    ⟨1,3,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 0, p 1, p 1, m 2, p 1, m 3, p 2, m 3, m 3], [p 2, p 3, p 2, p 1, p 0,
    m 1, m 2, m 3, p 2, p 3, p 3, p 2, p 1, m 2, m 3, p 2, p 1, m 2, p 3, p 2, m 3],
    [⟨0,1,.negative⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨0,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨2,4,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.positive⟩, ⟨2,4,.positive⟩],
    [.flypeMixed 0 2 5 1, .rewrite 6 [⟨3,4,.positive⟩, ⟨2,4,.negative⟩], .rewrite 1
    [⟨3,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨2,3,.negative⟩], .trim 0]⟩,
  ⟨[p 0, p 0, p 0, m 1, m 0, m 0, p 1, p 1, m 2, p 1, m 3, p 2, m 3, m 3], [p 3, m 2, m 3, m 0, m 3,
    p 3, p 2, m 1, m 2, m 3, m 1, p 2, m 1, m 2, p 3, p 2, p 1, m 0, m 1, m 2, m 3, p 3, p 2, p 1, m
    0, m 1, m 2, m 3, m 0, p 2, m 1, m 2],
    [⟨0,1,.negative⟩, ⟨2,4,.positive⟩, ⟨2,4,.positive⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩,
    ⟨0,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,4,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩],
    [.stabilize 2 .negative, .rewrite 8 [⟨0,1,.negative⟩, ⟨3,4,.negative⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .flypeMixed 9 2 9 1, .trim 5, .rewrite 9 [⟨2,3,.positive⟩,
    ⟨3,4,.negative⟩], .rewrite 4 [⟨1,2,.negative⟩, ⟨0,3,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩,
    ⟨0,3,.positive⟩], .rewrite 2 [⟨0,1,.negative⟩, ⟨2,4,.negative⟩], .rewrite 9 [⟨0,1,.negative⟩,
    ⟨1,3,.positive⟩]]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases5423F_checked : cases5423F.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
