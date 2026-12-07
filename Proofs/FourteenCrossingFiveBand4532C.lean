import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[4,5,3,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases4532C : List Case := [
  ⟨[p 0, m 1, p 0, m 1, m 0, p 2, p 1, m 0, p 3, m 2, m 1, m 1, p 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩], [.turn 0 7, .rewrite 0
    [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [], .rewrite 1
    [⟨1,2,.negative⟩, ⟨0,2,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨1,2,.positive⟩], .flypeMixed 6
    2 6 0, .rewrite 8 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .rewrite 11 [⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩], .rewrite 11 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .rewrite 11 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨1,3,.positive⟩,
    ⟨2,3,.negative⟩], .rewrite 11 [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 10 [⟨3,4,.positive⟩,
    ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 0, p 2, p 1, p 0, m 3, p 2, m 1, m 1, m 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩], [.turn 0 4, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [], .rewrite 10 [⟨0,3,.positive⟩, ⟨2,3,.positive⟩], .rewrite 11 [⟨0,3,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 11 [⟨1,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 9 [⟨0,1,.positive⟩,
    ⟨2,3,.negative⟩], .rewrite 2 [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .rewrite 11 [⟨1,2,.positive⟩,
    ⟨2,3,.negative⟩]]⟩,
  ⟨[p 0, p 1, m 0, p 1, p 0, m 2, m 1, m 0, m 3, p 2, m 1, m 1, m 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩], [.turn 0 7, .rewrite 0
    [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [], .turn 0 5, .rewrite 0
    [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 11,
    .rewrite 2 [⟨0,1,.negative⟩, ⟨1,2,.negative⟩], .turn 0 10, .rewrite 3 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 9, .rewrite 4 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .turn 0 8, .rewrite
    5 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 7, .rewrite 6 [], .rewrite 2 [⟨2,3,.negative⟩,
    ⟨0,1,.positive⟩], .turn 0 8, .rewrite 0 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 2 [], .rewrite 6 [⟨2,3,.negative⟩,
    ⟨0,3,.positive⟩], .trim 2]⟩,
  ⟨[p 0, p 1, m 0, p 1, m 0, m 2, m 1, p 0, m 1, p 3, m 2, p 1, p 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩], [.turn 0 4, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [], .rewrite 0 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2 [], .turn 0 1, .rewrite 0 [⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .turn 0 9, .rewrite 2
    [⟨0,1,.negative⟩, ⟨2,3,.positive⟩], .turn 0 8, .rewrite 3 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩],
    .turn 0 7, .rewrite 4 [], .trim 2]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases4532C_checked : cases4532C.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
