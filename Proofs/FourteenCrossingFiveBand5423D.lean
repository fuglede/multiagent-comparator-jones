import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[5,4,2,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases5423D : List Case := [
  ⟨[p 0, p 0, p 0, m 1, m 0, m 0, p 2, m 1, p 3, p 3, m 2, m 1, m 1, p 3], [p 1, p 0, p 1, p 0, p 0,
    p 2, p 1, m 2, p 1, p 2, p 3, p 3],
    [⟨2,3,.negative⟩, ⟨1,3,.positive⟩, ⟨1,3,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩,
    ⟨3,4,.negative⟩], []⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 0, m 2, p 1, m 3, m 3, p 2, p 1, p 1, m 3], [m 1, p 3, p 2, p 1, m 0,
    m 1, m 2, m 3, m 3, m 0, m 1],
    [⟨1,2,.positive⟩, ⟨1,2,.positive⟩, ⟨2,4,.positive⟩, ⟨1,2,.negative⟩, ⟨0,3,.negative⟩,
    ⟨1,3,.positive⟩], []⟩,
  ⟨[p 0, p 0, p 0, m 1, m 0, m 0, p 2, m 1, p 3, m 2, m 1, m 1, p 3, p 3], [p 1, p 2, p 0, p 1, p 2,
    p 3, p 3, p 3],
    [⟨1,3,.negative⟩, ⟨3,4,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩], []⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 0, m 2, p 1, m 3, p 2, p 1, p 1, m 3, m 3], [m 1, m 3, m 3, m 1, m 3,
    m 0, m 1],
    [⟨1,2,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.positive⟩, ⟨2,4,.positive⟩, ⟨0,1,.negative⟩,
    ⟨1,3,.negative⟩], [.trim 4]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases5423D_checked : cases5423D.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
