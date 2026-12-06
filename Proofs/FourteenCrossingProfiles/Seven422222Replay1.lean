import Proofs.FourteenCrossingProfileBatches
import Proofs.ArtinWordReversing

namespace Jones.FourteenCrossing.Seven422222Replay1

open SignedArtin

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩
def input : BraidWord 6 := [p 0, p 0, p 0, p 1, m 0, m 5, p 4, m 3, m 2, m 1, m 5, p 4, p 3, m 2]
private def conjugator : BraidWord 6 := [p 3, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m 5, p 1, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 2, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 4, p 3, m 4, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, p 3, p 1, p 0, m 1, p 4, p 2, p 3]
private def seed : BraidWord 6 := [m 2, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m 5, m 1, p 2, p 1, m 0, m 1, m 2, m 3, m 4, p 5, p 2, p 1, m 2, p 5, p 3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem bridge : WordReversing.check 600 340 (conjugator ++ input ++ inverse conjugator) seed = true := by decide +kernel

private def edits : List BraidMarkovReplay.Edit := [
  .fixed 6 [.cycle 11,.cycle 3], .trim 23 true, .fixed 5 [.cycle 2,.cycle 20,.cancel 0 0,.cycle 1,.cycle
  19,.cancel 0 0], .fixed 5 [.cycle 7], .fixed 5 [.cycle 2,.insert 2 .negative,.cycle 19], .fixed 5
  [.cycle 3,.exposeCycle 1,.cycle 20,.cycle 1,.braid 0 0 0,.cycle 20,.cycle 3,.exposeCycle 1,.cycle
  20,.cycle 18,.cycle 4,.exposeCycle 1,.cycle 20,.cycle 17,.cycle 5,.exposeCycle 1,.cycle 20,.cycle
  16,.cycle 6,.braid 0 0 0,.cycle 15,.cycle 8,.exposeCycle 1,.cycle 20,.cycle 13], .fixed 5 [.cycle 18],
  .fixed 5 [.cycle 12,.exposeCycle 1,.cycle 20], .fixed 5 [.cycle 9], .fixed 5 [.cycle 13,.cancel 0 0],
  .fixed 5 [.cycle 19,.insert 0 .negative,.cycle 2,.cycle 20,.insert 1 .negative,.cycle 3,.cycle
  21,.insert 2 .negative,.cycle 4,.cycle 22,.insert 3 .negative,.cycle 5,.cycle 23,.insert 4
  .negative,.cycle 6,.cycle 24,.cycle 24,.insert 1 .negative,.cycle 7,.cycle 25,.insert 2 .negative,.cycle
  8,.cycle 26,.insert 3 .negative,.cycle 9,.cycle 27,.insert 4 .negative,.cycle 10,.cycle 17,.braid 0 0
  0,.cycle 20,.cycle 19,.exposeCycle 1,.cycle 36,.cycle 18,.cycle 20,.exposeCycle 1,.cycle 36,.cycle
  17,.cycle 21,.exposeCycle 1,.cycle 36,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle
  15,.exposeCycle 1,.cycle 36,.cycle 22,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 17,.braid 0 0
  0,.cycle 20,.cycle 19,.exposeCycle 1,.cycle 36,.cycle 18,.cycle 20,.exposeCycle 1,.cycle 36,.cycle
  17,.cycle 16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle 15,.exposeCycle 1,.cycle 36,.cycle 22,.cycle
  17,.braid 0 0 0,.cycle 20,.cycle 19,.exposeCycle 1,.cycle 36,.cycle 18,.cycle 16,.exposeCycle 1,.cycle
  36,.cycle 21,.cycle 17,.braid 0 0 0,.cycle 20,.cycle 22,.cancel 0 0,.cycle 13,.cycle 21,.cancel 0
  0,.cycle 12,.cycle 20,.cancel 0 0,.cycle 11,.cycle 19,.cancel 0 0,.cycle 10,.cycle 18,.cancel 0 0,.cycle
  9,.cycle 18,.insert 4 .negative,.cycle 11,.cycle 13,.exposeCycle 1,.cycle 28,.cycle 16,.cycle 14,.braid
  0 0 0,.cycle 15,.cycle 16,.exposeCycle 1,.cycle 28,.cycle 13,.cycle 17,.exposeCycle 1,.cycle 28,.cycle
  12,.cycle 12,.braid 0 0 0,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle 15,.exposeCycle
  1,.cycle 28,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 28,.cycle 13,.cycle 11,.exposeCycle 1,.cycle
  28,.cycle 18,.cycle 12,.braid 0 0 0,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle
  15,.exposeCycle 1,.cycle 28,.cycle 14,.cycle 10,.exposeCycle 1,.cycle 28,.cycle 19,.cycle
  11,.exposeCycle 1,.cycle 28,.cycle 18,.cycle 12,.exposeCycle 1,.cycle 28,.cycle 17,.cycle 13,.braid 0 0
  0,.cycle 16,.cycle 7,.braid 0 0 0,.cycle 22,.cycle 9,.cancel 0 0,.cycle 18,.cycle 8,.cancel 0 0,.cycle
  17,.cycle 8,.insert 1 .negative,.cycle 19,.cycle 9,.insert 2 .negative,.cycle 20,.cycle 10,.insert 3
  .negative,.cycle 21,.cycle 11,.insert 4 .negative,.cycle 22,.cycle 6,.exposeCycle 1,.cycle 32,.cycle
  27,.cycle 7,.exposeCycle 1,.cycle 32,.cycle 26,.cycle 8,.exposeCycle 1,.cycle 32,.cycle 25,.cycle
  9,.braid 0 0 0,.cycle 24,.cycle 5,.exposeCycle 1,.cycle 32,.cycle 28,.cycle 6,.exposeCycle 1,.cycle
  32,.cycle 27,.cycle 7,.braid 0 0 0,.cycle 26,.cycle 9,.exposeCycle 1,.cycle 32,.cycle 24,.cycle
  4,.cancel 0 0,.cycle 27,.cycle 3,.cancel 0 0,.cycle 26,.cycle 2,.cancel 0 0,.cycle 25,.cycle 1,.cancel 0
  0,.cycle 24,.cancel 0 0,.cycle 23,.insert 0 .negative,.cycle 2,.cycle 24,.insert 1 .negative,.cycle
  3,.cycle 25,.insert 2 .negative,.cycle 4,.cycle 26,.insert 3 .negative,.cycle 5,.cycle 27,.insert 4
  .negative,.cycle 6,.cycle 28,.cycle 22,.braid 0 0 0,.cycle 11,.cycle 24,.exposeCycle 1,.cycle 32,.cycle
  9,.cycle 25,.exposeCycle 1,.cycle 32,.cycle 8,.cycle 26,.exposeCycle 1,.cycle 32,.cycle 7,.cycle
  21,.exposeCycle 1,.cycle 32,.cycle 12,.cycle 20,.exposeCycle 1,.cycle 32,.cycle 13,.cycle
  19,.exposeCycle 1,.cycle 32,.cycle 14,.cycle 22,.braid 0 0 0,.cycle 11,.cycle 24,.exposeCycle 1,.cycle
  32,.cycle 9,.cycle 25,.exposeCycle 1,.cycle 32,.cycle 8,.cycle 21,.exposeCycle 1,.cycle 32,.cycle
  12,.cycle 20,.exposeCycle 1,.cycle 32,.cycle 13,.cycle 22,.braid 0 0 0,.cycle 11,.cycle 24,.exposeCycle
  1,.cycle 32,.cycle 9,.cycle 21,.exposeCycle 1,.cycle 32,.cycle 12,.cycle 22,.braid 0 0 0,.cycle
  11,.cycle 27,.cancel 0 0,.cycle 4,.cycle 26,.cancel 0 0,.cycle 3,.cycle 25,.cancel 0 0,.cycle 2,.cycle
  24,.cancel 0 0,.cycle 1,.cycle 18,.exposeCycle 1,.cycle 24,.cycle 7,.cycle 19,.exposeCycle 1,.cycle
  24,.cycle 6,.cycle 20,.exposeCycle 1,.cycle 24,.cycle 5,.cycle 21,.braid 0 0 0,.cycle 4,.cycle 15,.braid
  0 0 0,.cycle 10,.cycle 17,.cancel 0 0,.cycle 6,.cycle 17,.insert 2 .negative,.cycle 8,.cycle 18,.insert
  3 .negative,.cycle 9,.cycle 19,.insert 4 .negative,.cycle 10,.cycle 14,.exposeCycle 1,.cycle 28,.cycle
  15,.cycle 15,.exposeCycle 1,.cycle 28,.cycle 14,.cycle 16,.braid 0 0 0,.cycle 13,.cycle 18,.exposeCycle
  1,.cycle 28,.cycle 11,.cycle 13,.exposeCycle 1,.cycle 28,.cycle 16,.cycle 14,.exposeCycle 1,.cycle
  28,.cycle 15,.cycle 15,.exposeCycle 1,.cycle 28,.cycle 14,.cycle 16,.braid 0 0 0,.cycle 13,.cycle
  12,.exposeCycle 1,.cycle 28,.cycle 17,.cycle 13,.exposeCycle 1,.cycle 28,.cycle 16,.cycle 14,.braid 0 0
  0,.cycle 15,.cycle 16,.exposeCycle 1,.cycle 28,.cycle 13,.cycle 11,.exposeCycle 1,.cycle 28,.cycle
  18,.cycle 12,.braid 0 0 0,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle 15,.exposeCycle
  1,.cycle 28,.cycle 14,.cycle 10,.braid 0 0 0,.cycle 19,.cycle 12,.exposeCycle 1,.cycle 28,.cycle
  17,.cycle 13,.exposeCycle 1,.cycle 28,.cycle 16,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle
  9,.exposeCycle 1,.cycle 28,.cycle 20,.cycle 10,.braid 0 0 0,.cycle 19,.cycle 12,.exposeCycle 1,.cycle
  28,.cycle 17,.cycle 13,.exposeCycle 1,.cycle 28,.cycle 16,.cycle 8,.exposeCycle 1,.cycle 28,.cycle
  21,.cycle 9,.exposeCycle 1,.cycle 28,.cycle 20,.cycle 10,.braid 0 0 0,.cycle 19,.cycle 12,.exposeCycle
  1,.cycle 28,.cycle 17,.cycle 7,.exposeCycle 1,.cycle 28,.cycle 22,.cycle 8,.exposeCycle 1,.cycle
  28,.cycle 21,.cycle 9,.exposeCycle 1,.cycle 28,.cycle 20,.cycle 10,.braid 0 0 0,.cycle 19,.cycle
  6,.exposeCycle 1,.cycle 28,.cycle 23,.cycle 7,.exposeCycle 1,.cycle 28,.cycle 22,.cycle 8,.braid 0 0
  0,.cycle 21,.cycle 10,.exposeCycle 1,.cycle 28,.cycle 19,.cycle 5,.exposeCycle 1,.cycle 28,.cycle
  24,.cycle 6,.braid 0 0 0,.cycle 23,.cycle 8,.exposeCycle 1,.cycle 28,.cycle 21,.cycle 9,.exposeCycle
  1,.cycle 28,.cycle 20,.cycle 4,.cancel 0 0,.cycle 23,.cycle 3,.cancel 0 0,.cycle 22,.cycle 2,.cancel 0
  0,.cycle 21,.cycle 1,.cancel 0 0,.cycle 20,.cancel 0 0,.cycle 2,.cycle 4], .trim 18 true, .fixed 4
  [.cycle 3,.cycle 14,.cancel 0 0,.cycle 2,.cycle 13,.cancel 0 0,.cycle 1,.cycle 12,.cancel 0 0,.cycle
  12,.insert 3 .positive,.cycle 2,.cycle 13,.insert 2 .positive,.cycle 3,.cycle 14,.insert 1
  .positive,.cycle 4,.cycle 15,.insert 0 .positive,.cycle 5,.cycle 16,.cycle 15,.exposeCycle 1,.cycle
  19,.cycle 5,.cycle 16,.braid 0 0 0,.cycle 4,.cycle 18,.exposeCycle 1,.cycle 19,.cycle 2,.cycle
  14,.exposeCycle 1,.cycle 19,.cycle 6,.cycle 15,.exposeCycle 1,.cycle 19,.cycle 5,.cycle 16,.braid 0 0
  0,.cycle 4,.cycle 13,.cancel 0 0,.cycle 5,.cycle 13,.insert 3 .positive,.cycle 7,.cycle 14,.insert 2
  .positive,.cycle 8,.cycle 15,.insert 1 .positive,.cycle 9,.cycle 16,.insert 0 .positive,.cycle 10,.cycle
  19,.braid 0 0 0,.cycle 7,.cycle 21,.exposeCycle 1,.cycle 25,.cycle 5,.cycle 18,.exposeCycle 1,.cycle
  25,.cycle 8,.cycle 19,.braid 0 0 0,.cycle 7,.cycle 22,.exposeCycle 1,.cycle 25,.cycle 4,.cycle
  21,.exposeCycle 1,.cycle 25,.cycle 5,.cycle 17,.exposeCycle 1,.cycle 25,.cycle 9,.cycle 18,.exposeCycle
  1,.cycle 25,.cycle 8,.cycle 19,.braid 0 0 0,.cycle 7,.cycle 12,.braid 0 0 0,.cycle 14,.cycle
  14,.exposeCycle 1,.cycle 25,.cycle 12,.cycle 15,.exposeCycle 1,.cycle 25,.cycle 11,.cycle 11,.cancel 0
  0,.cycle 13,.cycle 10,.cancel 0 0,.cycle 12,.cycle 9,.cancel 0 0,.cycle 11,.cycle 8,.cancel 0 0,.cycle
  10,.cycle 8,.insert 0 .positive,.cycle 12,.cycle 4,.exposeCycle 1,.cycle 19,.cycle 16,.cycle 5,.braid 0
  0 0,.cycle 15,.cycle 7,.exposeCycle 1,.cycle 19,.cycle 13,.cycle 3,.cancel 0 0,.cycle 15,.cycle
  2,.cancel 0 0,.cycle 14,.cycle 1,.cancel 0 0,.cycle 13,.cancel 0 0,.cycle 12,.insert 3 .positive,.cycle
  2,.cycle 13,.insert 2 .positive,.cycle 3,.cycle 14,.insert 1 .positive,.cycle 4,.cycle 15,.insert 0
  .positive,.cycle 5,.cycle 16,.cycle 15,.braid 0 0 0,.cycle 5,.cycle 17,.exposeCycle 1,.cycle 19,.cycle
  3,.cycle 18,.exposeCycle 1,.cycle 19,.cycle 2,.cycle 14,.exposeCycle 1,.cycle 19,.cycle 6,.cycle
  15,.braid 0 0 0,.cycle 5,.cycle 17,.exposeCycle 1,.cycle 19,.cycle 3,.cycle 13,.cancel 0 0,.cycle
  5,.cycle 12,.cancel 0 0,.cycle 4,.cycle 11,.cancel 0 0,.cycle 3,.cycle 10,.cancel 0 0,.cycle 2,.cycle
  10,.insert 0 .positive,.cycle 4,.cycle 7,.insert 2 .positive,.cycle 9,.cycle 8,.insert 1
  .positive,.cycle 10,.cycle 9,.insert 0 .positive,.cycle 11,.cycle 12,.braid 0 0 0,.cycle 8,.cycle
  14,.exposeCycle 1,.cycle 19,.cycle 6,.cycle 11,.exposeCycle 1,.cycle 19,.cycle 9,.cycle 12,.braid 0 0
  0,.cycle 8,.cycle 15,.exposeCycle 1,.cycle 19,.cycle 5,.cycle 14,.exposeCycle 1,.cycle 19,.cycle
  6,.cycle 10,.exposeCycle 1,.cycle 19,.cycle 10,.cycle 11,.exposeCycle 1,.cycle 19,.cycle 9,.cycle
  12,.braid 0 0 0,.cycle 8,.cycle 5,.exposeCycle 1,.cycle 19,.cycle 15,.cycle 6,.exposeCycle 1,.cycle
  19,.cycle 14,.cycle 7,.braid 0 0 0,.cycle 13,.cycle 4,.braid 0 0 0,.cycle 16,.cycle 6,.exposeCycle
  1,.cycle 19,.cycle 14,.cycle 7,.exposeCycle 1,.cycle 19,.cycle 13,.cycle 3,.cancel 0 0,.cycle 15,.cycle
  2,.cancel 0 0,.cycle 14,.cycle 1,.cancel 0 0,.cycle 13,.cancel 0 0]
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked : BraidMarkovReplay.checkTo ⟨6,seed⟩ shorteningTarget edits = true := by decide +kernel

theorem detects (knot : IsKnot ⟨6,input⟩) (unit : jonesCoefficient ⟨6,input⟩ = oneCoefficient) : IsUnknot ⟨6,input⟩ := by
  have equivalence := WordReversing.conjugate_check_sound 600 340 input seed conjugator bridge
  obtain ⟨short,shortens,shortTarget⟩ := BraidMarkovReplay.checkTo_sound checked
  have move := equivalence.trans shortens
  exact move.trans (detects_at_shorteningTarget short shortTarget (SingletonCut.isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit))

end Jones.FourteenCrossing.Seven422222Replay1
