import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[2,4,5,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases2453A : List Case := [
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, m 3, p 2, p 2, m 3, p 2, p 2, m 1, p 3], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 5 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [], .rewrite 2
    [⟨2,3,.positive⟩, ⟨2,4,.negative⟩], .flypeMixed 10 3 4 3, .rewrite 0 [⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 11 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨2,3,.negative⟩,
    ⟨2,4,.positive⟩], .trim 4]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, p 2, p 2, m 3, p 2, p 2, m 1, m 3], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩], [.turn 0 6, .rewrite 0
    [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [], .flypeMixed 10 2 5 4, .rewrite 0 [⟨3,4,.positive⟩, ⟨2,4,.negative⟩], .rewrite 1
    [⟨3,4,.positive⟩, ⟨2,4,.negative⟩], .rewrite 2 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11
    [⟨3,4,.positive⟩, ⟨2,3,.negative⟩]]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, p 2, p 2, p 2, m 1, m 3, p 2, m 3], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩], [.turn 0 6, .rewrite 0
    [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [], .flypeMixed 8 3 5 4, .rewrite 10 [⟨1,3,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨2,3,.positive⟩], .turn 0 6, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 9, .rewrite 4 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite
    5 [], .rewrite 9 [⟨2,3,.positive⟩, ⟨1,4,.negative⟩], .rewrite 1 [⟨1,2,.negative⟩,
    ⟨2,4,.negative⟩]]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, p 2, m 1, p 3, m 2, m 2, p 3], [p 2, p 0, p 3, p 2, p 1,
    m 2, m 3, p 1, p 2, p 3, p 3],
    [⟨0,1,.positive⟩, ⟨1,4,.positive⟩, ⟨1,2,.positive⟩, ⟨0,3,.positive⟩], []⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases2453A_checked : cases2453A.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
