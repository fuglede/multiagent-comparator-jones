import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[3,4,4,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases3443H : List Case := [
  ⟨[p 0, p 0, m 1, p 0, m 2, p 3, m 2, p 1, p 3, m 2, p 3, p 2, m 1, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩], [.stabilize 10 .negative,
    .turn 0 14, .rewrite 0 [⟨4,5,.negative⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩,
    ⟨2,3,.negative⟩], .turn 0 14, .rewrite 2 [], .rewrite 9 [⟨3,4,.positive⟩, ⟨1,2,.positive⟩],
    .rewrite 11 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .flypeMixed 1 2 11 3, .rewrite 11
    [⟨3,4,.negative⟩, ⟨2,3,.positive⟩], .rewrite 2 [⟨1,2,.positive⟩, ⟨3,4,.negative⟩], .rewrite 1
    [⟨3,5,.negative⟩, ⟨3,4,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .trim 5]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 3, m 2, p 1, p 3, m 2, p 3, m 2, m 1, m 1], [p 2, p 3, p 2, p 1, m 2,
    m 3, p 0, p 3, p 1, p 2, p 3],
    [⟨1,3,.negative⟩, ⟨1,3,.negative⟩, ⟨0,1,.positive⟩, ⟨3,4,.positive⟩, ⟨1,4,.positive⟩,
    ⟨3,4,.positive⟩, ⟨0,2,.negative⟩, ⟨1,4,.negative⟩, ⟨2,4,.positive⟩, ⟨0,1,.positive⟩], [.rewrite
    4 [⟨3,4,.positive⟩, ⟨1,3,.positive⟩], .rewrite 3 [⟨2,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 9
    [⟨0,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 5 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 3
    [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 6 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 2
    [⟨0,4,.positive⟩, ⟨0,3,.negative⟩], .rewrite 9 [⟨0,4,.positive⟩, ⟨3,4,.negative⟩], .rewrite 3
    [⟨3,4,.positive⟩, ⟨1,3,.positive⟩], .rewrite 9 [⟨0,4,.positive⟩, ⟨0,3,.negative⟩], .rewrite 1
    [⟨1,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 9 [⟨1,3,.positive⟩, ⟨0,4,.positive⟩], .rewrite 9
    [⟨1,3,.positive⟩, ⟨1,4,.negative⟩], .trim 3, .turn 1 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, p 3, p 3, m 2, m 2, m 3, p 2, m 1, m 1], [p 2, p 3, p 2, p 1, m 2,
    m 3, p 0, p 3, p 1, p 2],
    [⟨1,3,.negative⟩, ⟨1,3,.negative⟩, ⟨0,1,.positive⟩, ⟨3,4,.positive⟩, ⟨1,4,.positive⟩,
    ⟨3,4,.positive⟩, ⟨0,2,.negative⟩, ⟨1,4,.negative⟩, ⟨2,4,.positive⟩, ⟨0,1,.positive⟩], [.rewrite
    4 [⟨3,4,.positive⟩, ⟨1,3,.positive⟩], .rewrite 3 [⟨2,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 9
    [⟨0,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 5 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 3
    [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 6 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 2
    [⟨0,4,.positive⟩, ⟨0,3,.negative⟩], .rewrite 9 [⟨0,4,.positive⟩, ⟨3,4,.negative⟩], .rewrite 3
    [⟨3,4,.positive⟩, ⟨1,3,.positive⟩], .rewrite 9 [⟨0,4,.positive⟩, ⟨0,3,.negative⟩], .rewrite 1
    [⟨1,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 9 [⟨1,3,.positive⟩, ⟨0,4,.positive⟩], .rewrite 9
    [⟨1,3,.positive⟩, ⟨1,4,.negative⟩], .trim 3, .turn 1 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 2, m 2, p 3, p 3, p 2, m 1, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩], [.stabilize 0 .negative,
    .turn 0 9, .rewrite 0 [⟨2,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩,
    ⟨2,3,.negative⟩], .turn 0 14, .rewrite 2 [], .rewrite 10 [⟨2,4,.positive⟩, ⟨3,4,.negative⟩],
    .rewrite 1 [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .rewrite 11 [⟨2,3,.positive⟩, ⟨3,4,.negative⟩]]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases3443H_checked : cases3443H.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
