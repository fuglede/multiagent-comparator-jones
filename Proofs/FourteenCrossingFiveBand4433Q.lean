import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[4,4,3,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases4433Q : List Case := [
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 3, p 2, m 3, p 2, m 1, m 1], [p 2, p 3, p 2, p 1, m 2,
    m 3, p 3, p 1, p 2],
    [⟨1,3,.negative⟩, ⟨1,4,.positive⟩, ⟨0,4,.positive⟩, ⟨1,3,.positive⟩, ⟨0,2,.negative⟩,
    ⟨0,4,.negative⟩, ⟨1,4,.negative⟩, ⟨2,4,.positive⟩, ⟨0,4,.positive⟩, ⟨0,2,.positive⟩], [.rewrite
    6 [⟨2,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .flypeMixed 2 1 3 3, .rewrite 0 [⟨3,4,.positive⟩,
    ⟨1,3,.positive⟩], .rewrite 1 [⟨0,4,.positive⟩, ⟨1,3,.positive⟩], .turn 0 9, .rewrite 2 [], .turn
    2 0]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, p 2, m 3, m 3, p 2, m 1, m 1], [p 2, p 3, p 2, p 1, m 2,
    m 3, p 3, p 1, p 2],
    [⟨1,3,.negative⟩, ⟨1,4,.positive⟩, ⟨0,4,.positive⟩, ⟨1,3,.positive⟩, ⟨0,2,.negative⟩,
    ⟨1,4,.negative⟩, ⟨0,1,.negative⟩, ⟨2,4,.positive⟩, ⟨1,4,.positive⟩, ⟨0,2,.positive⟩], [.rewrite
    6 [⟨2,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 8
    [⟨2,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 9 [⟨0,4,.positive⟩, ⟨0,2,.negative⟩], .flypeMixed 6
    1 3 3, .rewrite 0 [⟨3,4,.positive⟩, ⟨1,3,.positive⟩], .rewrite 1 [⟨0,4,.positive⟩,
    ⟨1,3,.positive⟩], .turn 0 9, .rewrite 2 [], .turn 2 0]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, m 1, p 2, m 3, m 3, p 2, p 1, m 3, p 2, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩], [.stabilize 0 .negative,
    .turn 0 6, .rewrite 0 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 14, .rewrite 2 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 12, .rewrite 4 [], .rewrite 1
    [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .trim 5, .flypeMixed 0 3 4 0, .rewrite 11 [⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .trim 2]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, m 1, p 2, m 3, p 2, p 1, m 3, m 3, p 2, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩,
    ⟨3,4,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩], [.stabilize 0 .negative,
    .turn 0 6, .rewrite 0 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 14, .rewrite 2 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 3 [], .rewrite 2 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .trim 5, .flypeMixed 0 3 4 0,
    .rewrite 11 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩],
    .trim 2]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases4433Q_checked : cases4433Q.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
