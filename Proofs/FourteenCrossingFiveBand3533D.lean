import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[3,5,3,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases3533D : List Case := [
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, m 1, m 1, m 1, p 3, p 2, p 2, m 3, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩], [.turn 0 9, .rewrite 0
    [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [], .flypeMixed 0 1 5 3, .rewrite 11 [⟨3,4,.positive⟩, ⟨2,3,.positive⟩], .rewrite 11
    [⟨3,4,.positive⟩, ⟨2,3,.positive⟩]]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases3533D_checked : cases3533D.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
