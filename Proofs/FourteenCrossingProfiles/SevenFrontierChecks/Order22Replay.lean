import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22Data

/-! A shortening through two flypes with distinct band endpoints. -/

namespace Jones.FourteenCrossing.SevenFrontier.Order22

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

private def conjugator : BraidWord 6 :=
  [m 2, p 5, p 4, p 3, p 2, m 1, m 2, m 3, m 4, m 5, p 3, m 2,
    m 3, p 5, m 4, m 5, p 5, p 4, p 3, m 2, m 3, m 4, m 5, m 3,
    p 5, p 4, m 3, m 4, m 5, m 5, p 4, p 3, m 2, m 3, m 4, p 5,
    p 4, p 3, p 2, m 1, m 2, m 3, m 4, m 5, m 3, m 5, p 5, p 4,
    p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 4, m 5, p 1, m 0, m 1]

private def bands : BandMarkovReplay.Word :=
  [⟨0,5,.positive⟩, ⟨3,5,.positive⟩, ⟨2,4,.negative⟩, ⟨4,6,.negative⟩,
    ⟨0,1,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩, ⟨5,6,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,6,.positive⟩]

private def edits : List BandMarkovReplay.Edit :=
  [.rewrite 5 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩],
    .rewrite 1 [⟨5,6,.negative⟩, ⟨0,1,.negative⟩],
    .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩],
    .rewrite 1 [⟨0,6,.positive⟩, ⟨0,1,.negative⟩],
    .rewrite 7 [⟨5,6,.negative⟩, ⟨3,4,.negative⟩],
    .rewrite 2 [⟨0,6,.positive⟩, ⟨2,3,.positive⟩],
    .rewrite 1 [⟨0,1,.negative⟩, ⟨2,3,.positive⟩],
    .rewrite 1 [⟨0,5,.positive⟩, ⟨2,3,.positive⟩],
    .rewrite 7 [⟨0,6,.positive⟩, ⟨3,4,.negative⟩],
    .rewrite 1 [⟨0,1,.negative⟩, ⟨3,4,.negative⟩],
    .rewrite 1 [⟨0,5,.positive⟩, ⟨3,4,.negative⟩],
    .flypeMixed 2 1 2 2,
    .rewrite 0 [⟨2,5,.positive⟩, ⟨2,3,.negative⟩],
    .rewrite 1 [⟨2,4,.positive⟩, ⟨3,4,.negative⟩],
    .rewrite 8 [⟨2,5,.positive⟩, ⟨3,4,.negative⟩],
    .rewrite 1 [⟨2,3,.positive⟩, ⟨3,4,.negative⟩],
    .flypeMixed 1 2 9 3,
    .rewrite 7 [⟨2,3,.negative⟩, ⟨3,5,.positive⟩],
    .rewrite 3 [⟨4,6,.negative⟩, ⟨3,6,.positive⟩],
    .trim 4,
    .turn 4 0]

def pendingShortening : SevenShortening :=
  ⟨pendingSigning, .mirror (.band false conjugator bands edits)⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem pendingShortening_checked : pendingShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order22
