import Proofs.ThirteenCrossingProfileReplays

/-! Explicit shortenings for the hinted four-strand profiles. -/

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

private def braidThenCancel (cuts : List Nat) : List BraidMarkovReplay.Edit :=
  [.fixed 3 ((cuts.flatMap fun cut => [.cycle cut,.braid 0 0 0]) ++ [.cycle 2,.cancel 0 0])]

def shortenings283 : ShorteningTable 3 :=
  [([p 0,m 1,p 0,m 1,m 1,m 2,p 1,p 1,p 2,p 1,p 1,p 2,m 1], braidThenCancel [4,1]),
   ([p 0,m 1,p 0,m 1,m 1,p 2,p 1,p 1,p 2,p 1,p 1,m 2,m 1], braidThenCancel [4,2]),
   ([p 0,m 1,p 0,m 1,m 2,m 1,m 1,m 2,p 1,p 1,p 1,p 1,p 2], braidThenCancel [3,2]),
   ([p 0,m 1,p 0,m 1,p 2,p 1,p 1,p 1,p 1,m 2,m 1,m 1,m 2], braidThenCancel [8,12,12,11]),
   ([p 0,m 1,p 0,m 1,m 1,m 1,m 2,p 1,p 1,p 2,p 1,p 1,p 2], braidThenCancel [5,1]),
   ([p 0,m 1,p 0,m 1,m 1,m 1,p 2,p 1,p 1,p 2,p 1,p 1,m 2], braidThenCancel [5,2])]

theorem shortenings283_checked : checkShorteningTable shortenings283 = true := by
  decide +kernel

private def tail625 : List BraidMarkovReplay.Edit :=
  [.fixed 3 [.cycle 2,.exposeCycle 5,.cycle 4,.braid 0 0 4],
   .flype 3 4 5 false,
   .fixed 3 [.braid 0 0 0,.cycle 12,.cancel 0 0]]

def shortenings625 : ShorteningTable 3 :=
  [([p 0,p 0,p 0,p 0,p 0,m 1,p 0,m 2,m 2,m 2,m 2,p 1,m 2],[.flype 7 4 5 false,.flype 6 5 6 true] ++ tail625),
   ([p 0,p 0,p 0,p 0,p 0,m 1,p 0,m 2,p 1,m 2,m 2,m 2,m 2],[.flype 0 5 6 true] ++ tail625)]

theorem shortenings625_checked : checkShorteningTable shortenings625 = true := by
  decide +kernel

private def shortenings355 : ShorteningTable 3 :=
  [([p 0,p 0,p 2,m 1,m 0,p 2,m 1,p 2,m 1,m 1,p 2,m 1,p 2],
    [.fixed 3 [.exposeCycle 2,.cycle 1,.braid 0 0 0,.cycle 12,.braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 2,p 1,m 0,m 2,m 1,m 1,p 2,m 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 12,.cancel 0 2]])]

private theorem shortenings355_checked : checkShorteningTable shortenings355 = true := by
  decide +kernel

def finish355 (w : BraidWord 3) : Bool :=
  powerShortens w || listedShortening shortenings355 w

theorem finish355_sound (w : BraidWord 3) (accepted : finish355 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with power | listed
  · exact powerShortens_sound w power knot unit
  · exact listedShortening_sound shortenings355 shortenings355_checked w listed knot unit

def shortenings292 : ShorteningTable 3 :=
  [([p 0,m 1,m 1,m 1,m 1,m 2,p 1,m 0,p 1,p 1,p 1,p 2,m 1],
    [.exchange 0 7 true, .fixed 3 [.cycle 6, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1,
     .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,m 1,m 1,m 1,m 1,p 2,p 1,m 0,p 1,p 1,p 1,m 2,m 1],
    [.fixed 3 [.cycle 10, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0,
     .cycle 10, .braid 0 0 1, .cycle 3, .braid 0 0 3], .trim 1 true])]

theorem shortenings292_checked : checkShorteningTable shortenings292 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
