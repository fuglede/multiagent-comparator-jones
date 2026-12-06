import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay15 : SevenShortening :=
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, m 4, p 3, p 5, m 4, p 3, p 5], .reverse (.mirror (.band
    false [p 2, m 1, m 2, p 5, m 4, m 5, m 3, m 4, p 5, p 4, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 4,
    m 5, m 0, m 3, m 4, p 5, p 4, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 4, m 5, p 4, p 3, p 2, m 1, m
    2, m 3, m 4, m 1, m 4, p 4, p 3, m 2, m 3, m 4, p 5, p 4, p 3, p 2, m 1, m 2, m 3, m 4, m 5, m
    2, m 5, m 1, m 2, m 3, m 0, m 1, m 2, p 4, m 3, m 4]
    [⟨2,3,.negative⟩,⟨3,4,.negative⟩,⟨0,5,.negative⟩,⟨1,2,.negative⟩,⟨0,3,.negative⟩,⟨3,5,.negative⟩,⟨5,6,.positive⟩,⟨0,1,.positive⟩,⟨4,6,.positive⟩,⟨1,3,.positive⟩]
    [.rewrite 2 [⟨1,2,.negative⟩,⟨0,5,.negative⟩],.rewrite 1
    [⟨0,3,.negative⟩,⟨3,5,.negative⟩],.rewrite 6 [⟨1,2,.negative⟩,⟨1,3,.positive⟩],.rewrite 2
    [⟨1,2,.negative⟩,⟨3,4,.negative⟩],.rewrite 9 [⟨1,2,.negative⟩,⟨2,3,.positive⟩],.rewrite 6
    [⟨0,1,.positive⟩,⟨5,6,.positive⟩],.rewrite 9 [⟨0,1,.positive⟩,⟨3,5,.negative⟩],.rewrite 9
    [⟨0,1,.positive⟩,⟨3,5,.negative⟩],.rewrite 9 [⟨1,3,.positive⟩,⟨0,3,.negative⟩],.trim 0,.rewrite
    3 [⟨0,1,.negative⟩,⟨3,5,.positive⟩],.rewrite 1 [⟨0,1,.negative⟩,⟨3,5,.positive⟩],.rewrite 1
    [⟨1,2,.positive⟩,⟨3,5,.positive⟩],.rewrite 1 [⟨2,5,.negative⟩,⟨3,5,.positive⟩],.trim 3]))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay15_checked : dualReplay15.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
