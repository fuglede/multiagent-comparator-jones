import Proofs.FourteenCrossingProfileBatches
import Proofs.ArtinWordReversing

namespace Jones.FourteenCrossing.Seven422222Replay4

open SignedArtin

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩
def input : BraidWord 6 := [p 0, p 0, p 0, p 1, m 0, p 5, m 4, m 3, p 2, m 1, p 5, m 4, m 3, m 2]
private def conjugator : BraidWord 6 := [p 2, p 3, p 2, p 1, p 0, m 1, m 2, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 5, p 0, p 2, p 1, m 2, p 3]
private def seed : BraidWord 6 := [m 5, m 4, p 3, p 2, m 1, m 2, m 3, m 0, p 2, m 1, m 2, p 5, p 4, p 3, p 1, p 0, m 1, p 2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem bridge : WordReversing.check 600 340 (conjugator ++ input ++ inverse conjugator) seed = true := by decide +kernel

private def edits : List BraidMarkovReplay.Edit := [
  .fixed 6 [.cycle 11], .fixed 6 [.cycle 2,.insert 5 .negative,.cycle 18], .fixed 6 [.cycle 3,.exposeCycle
  1,.cycle 19], .fixed 6 [.cycle 17], .fixed 6 [.cycle 4,.exposeCycle 1,.cycle 19,.cycle 1,.exposeCycle
  1,.cycle 19,.cycle 19,.cycle 2,.exposeCycle 1,.cycle 19,.cycle 18], .fixed 6 [.cycle 16], .fixed 6
  [.cycle 7,.exposeCycle 1,.cycle 19], .fixed 6 [.cycle 13], .fixed 6 [.cycle 8,.cancel 0 0], .fixed 6
  [.cycle 18,.insert 5 .positive,.cycle 2,.cycle 19,.insert 4 .positive,.cycle 3,.cycle 20,.insert 3
  .positive,.cycle 4,.cycle 21,.insert 2 .positive,.cycle 5,.cycle 22,.insert 1 .positive,.cycle 6,.cycle
  23,.insert 0 .positive,.cycle 7,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 29,.cycle 7,.cycle
  24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.braid 0 0 0,.cycle 5,.cycle 27,.exposeCycle 1,.cycle
  29,.cycle 3,.cycle 28,.exposeCycle 1,.cycle 29,.cycle 2,.cycle 22,.exposeCycle 1,.cycle 29,.cycle
  8,.cycle 23,.exposeCycle 1,.cycle 29,.cycle 7,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle
  25,.braid 0 0 0,.cycle 5,.cycle 27,.exposeCycle 1,.cycle 29,.cycle 3,.cycle 21,.exposeCycle 1,.cycle
  29,.cycle 9,.cycle 22,.exposeCycle 1,.cycle 29,.cycle 8,.cycle 23,.exposeCycle 1,.cycle 29,.cycle
  7,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.braid 0 0 0,.cycle 5,.cycle 20,.exposeCycle
  1,.cycle 29,.cycle 10,.cycle 21,.exposeCycle 1,.cycle 29,.cycle 9,.cycle 22,.exposeCycle 1,.cycle
  29,.cycle 8,.cycle 23,.braid 0 0 0,.cycle 7,.cycle 25,.exposeCycle 1,.cycle 29,.cycle 5,.cycle
  19,.exposeCycle 1,.cycle 29,.cycle 11,.cycle 20,.braid 0 0 0,.cycle 10,.cycle 22,.exposeCycle 1,.cycle
  29,.cycle 8,.cycle 23,.exposeCycle 1,.cycle 29,.cycle 7,.cycle 24,.exposeCycle 1,.cycle 29,.cycle
  6,.cycle 18,.cancel 0 0,.cycle 10,.cycle 18,.insert 3 .positive,.cycle 12,.cycle 19,.insert 2
  .positive,.cycle 13,.cycle 20,.insert 1 .positive,.cycle 14,.cycle 21,.insert 0 .positive,.cycle
  15,.cycle 25,.braid 0 0 0,.cycle 11,.cycle 27,.exposeCycle 1,.cycle 35,.cycle 9,.cycle 24,.exposeCycle
  1,.cycle 35,.cycle 12,.cycle 25,.braid 0 0 0,.cycle 11,.cycle 28,.exposeCycle 1,.cycle 35,.cycle
  8,.cycle 27,.exposeCycle 1,.cycle 35,.cycle 9,.cycle 23,.exposeCycle 1,.cycle 35,.cycle 13,.cycle
  24,.exposeCycle 1,.cycle 35,.cycle 12,.cycle 25,.braid 0 0 0,.cycle 11,.cycle 29,.exposeCycle 1,.cycle
  35,.cycle 7,.cycle 28,.exposeCycle 1,.cycle 35,.cycle 8,.cycle 27,.exposeCycle 1,.cycle 35,.cycle
  9,.cycle 22,.exposeCycle 1,.cycle 35,.cycle 14,.cycle 23,.exposeCycle 1,.cycle 35,.cycle 13,.cycle
  24,.exposeCycle 1,.cycle 35,.cycle 12,.cycle 25,.braid 0 0 0,.cycle 11,.cycle 15,.exposeCycle 1,.cycle
  35,.cycle 21,.cycle 16,.exposeCycle 1,.cycle 35,.cycle 20,.cycle 17,.braid 0 0 0,.cycle 19,.cycle
  19,.exposeCycle 1,.cycle 35,.cycle 17,.cycle 20,.exposeCycle 1,.cycle 35,.cycle 16,.cycle
  14,.exposeCycle 1,.cycle 35,.cycle 22,.cycle 15,.exposeCycle 1,.cycle 35,.cycle 21,.cycle
  16,.exposeCycle 1,.cycle 35,.cycle 20,.cycle 17,.braid 0 0 0,.cycle 19,.cycle 19,.exposeCycle 1,.cycle
  35,.cycle 17,.cycle 13,.exposeCycle 1,.cycle 35,.cycle 23,.cycle 14,.exposeCycle 1,.cycle 35,.cycle
  22,.cycle 15,.braid 0 0 0,.cycle 21,.cycle 17,.exposeCycle 1,.cycle 35,.cycle 19,.cycle 18,.exposeCycle
  1,.cycle 35,.cycle 18,.cycle 12,.exposeCycle 1,.cycle 35,.cycle 24,.cycle 13,.exposeCycle 1,.cycle
  35,.cycle 23,.cycle 14,.exposeCycle 1,.cycle 35,.cycle 22,.cycle 15,.exposeCycle 1,.cycle 35,.cycle
  21,.cycle 16,.braid 0 0 0,.cycle 20,.cycle 11,.exposeCycle 1,.cycle 35,.cycle 25,.cycle 12,.braid 0 0
  0,.cycle 24,.cycle 14,.exposeCycle 1,.cycle 35,.cycle 22,.cycle 15,.exposeCycle 1,.cycle 35,.cycle
  21,.cycle 16,.exposeCycle 1,.cycle 35,.cycle 20,.cycle 10,.exposeCycle 1,.cycle 35,.cycle 26,.cycle
  11,.exposeCycle 1,.cycle 35,.cycle 25,.cycle 12,.braid 0 0 0,.cycle 24,.cycle 14,.exposeCycle 1,.cycle
  35,.cycle 22,.cycle 15,.exposeCycle 1,.cycle 35,.cycle 21,.cycle 9,.exposeCycle 1,.cycle 35,.cycle
  27,.cycle 10,.exposeCycle 1,.cycle 35,.cycle 26,.cycle 11,.exposeCycle 1,.cycle 35,.cycle 25,.cycle
  12,.braid 0 0 0,.cycle 24,.cycle 14,.exposeCycle 1,.cycle 35,.cycle 22,.cycle 8,.exposeCycle 1,.cycle
  35,.cycle 28,.cycle 9,.exposeCycle 1,.cycle 35,.cycle 27,.cycle 10,.braid 0 0 0,.cycle 26,.cycle
  12,.exposeCycle 1,.cycle 35,.cycle 24,.cycle 13,.exposeCycle 1,.cycle 35,.cycle 23,.cycle 7,.exposeCycle
  1,.cycle 35,.cycle 29,.cycle 8,.braid 0 0 0,.cycle 28,.cycle 10,.exposeCycle 1,.cycle 35,.cycle
  26,.cycle 11,.exposeCycle 1,.cycle 35,.cycle 25,.cycle 12,.exposeCycle 1,.cycle 35,.cycle 24,.cycle
  6,.braid 0 0 0,.cycle 30,.cycle 8,.exposeCycle 1,.cycle 35,.cycle 28,.cycle 9,.exposeCycle 1,.cycle
  35,.cycle 27,.cycle 10,.exposeCycle 1,.cycle 35,.cycle 26,.cycle 11,.exposeCycle 1,.cycle 35,.cycle
  25,.cycle 5,.cancel 0 0,.cycle 29,.cycle 4,.cancel 0 0,.cycle 28,.cycle 3,.cancel 0 0,.cycle 27,.cycle
  2,.cancel 0 0,.cycle 26,.cycle 1,.cancel 0 0,.cycle 25,.cancel 0 0,.cycle 1], .trim 23 false, .fixed 5
  [.cycle 23,.insert 0 .negative,.cycle 2,.cycle 24,.insert 1 .negative,.cycle 3,.cycle 25,.insert 2
  .negative,.cycle 4,.cycle 26,.insert 3 .negative,.cycle 5,.cycle 27,.insert 4 .negative,.cycle 6,.cycle
  28,.cycle 27,.exposeCycle 1,.cycle 32,.cycle 6,.cycle 28,.exposeCycle 1,.cycle 32,.cycle 5,.cycle
  29,.braid 0 0 0,.cycle 4,.cycle 31,.exposeCycle 1,.cycle 32,.cycle 2,.cycle 26,.exposeCycle 1,.cycle
  32,.cycle 7,.cycle 27,.braid 0 0 0,.cycle 6,.cycle 29,.exposeCycle 1,.cycle 32,.cycle 4,.cycle
  30,.exposeCycle 1,.cycle 32,.cycle 3,.cycle 25,.braid 0 0 0,.cycle 8,.cycle 27,.exposeCycle 1,.cycle
  32,.cycle 6,.cycle 28,.exposeCycle 1,.cycle 32,.cycle 5,.cycle 29,.exposeCycle 1,.cycle 32,.cycle
  4,.cycle 24,.exposeCycle 1,.cycle 32,.cycle 9,.cycle 25,.braid 0 0 0,.cycle 8,.cycle 27,.exposeCycle
  1,.cycle 32,.cycle 6,.cycle 28,.exposeCycle 1,.cycle 32,.cycle 5,.cycle 23,.exposeCycle 1,.cycle
  32,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 32,.cycle 9,.cycle 25,.exposeCycle 1,.cycle 32,.cycle
  8,.cycle 26,.braid 0 0 0,.cycle 7,.cycle 17,.braid 0 0 0,.cycle 16,.cycle 19,.exposeCycle 1,.cycle
  32,.cycle 14,.cycle 20,.exposeCycle 1,.cycle 32,.cycle 13,.cycle 21,.exposeCycle 1,.cycle 32,.cycle
  12,.cycle 16,.exposeCycle 1,.cycle 32,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 32,.cycle 18,.cycle
  14,.exposeCycle 1,.cycle 32,.cycle 19,.cycle 17,.braid 0 0 0,.cycle 16,.cycle 19,.exposeCycle 1,.cycle
  32,.cycle 14,.cycle 20,.exposeCycle 1,.cycle 32,.cycle 13,.cycle 16,.exposeCycle 1,.cycle 32,.cycle
  17,.cycle 15,.exposeCycle 1,.cycle 32,.cycle 18,.cycle 17,.braid 0 0 0,.cycle 16,.cycle 19,.exposeCycle
  1,.cycle 32,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 32,.cycle 17,.cycle 17,.braid 0 0 0,.cycle
  16,.cycle 22,.cancel 0 0,.cycle 9,.cycle 21,.cancel 0 0,.cycle 8,.cycle 20,.cancel 0 0,.cycle 7,.cycle
  19,.cancel 0 0,.cycle 6,.cycle 18,.cancel 0 0,.cycle 5,.cycle 18,.insert 4 .negative,.cycle 7,.cycle
  13,.exposeCycle 1,.cycle 24,.cycle 12,.cycle 14,.exposeCycle 1,.cycle 24,.cycle 11,.cycle 15,.braid 0 0
  0,.cycle 10,.cycle 17,.exposeCycle 1,.cycle 24,.cycle 8,.cycle 12,.exposeCycle 1,.cycle 24,.cycle
  13,.cycle 13,.braid 0 0 0,.cycle 12,.cycle 15,.exposeCycle 1,.cycle 24,.cycle 10,.cycle 16,.exposeCycle
  1,.cycle 24,.cycle 9,.cycle 11,.exposeCycle 1,.cycle 24,.cycle 14,.cycle 12,.exposeCycle 1,.cycle
  24,.cycle 13,.cycle 13,.braid 0 0 0,.cycle 12,.cycle 15,.exposeCycle 1,.cycle 24,.cycle 10,.cycle
  10,.braid 0 0 0,.cycle 15,.cycle 12,.exposeCycle 1,.cycle 24,.cycle 13,.cycle 13,.exposeCycle 1,.cycle
  24,.cycle 12,.cycle 14,.exposeCycle 1,.cycle 24,.cycle 11,.cycle 9,.exposeCycle 1,.cycle 24,.cycle
  16,.cycle 10,.exposeCycle 1,.cycle 24,.cycle 15,.cycle 11,.exposeCycle 1,.cycle 24,.cycle 14,.cycle
  12,.braid 0 0 0,.cycle 13,.cycle 8,.exposeCycle 1,.cycle 24,.cycle 17,.cycle 9,.exposeCycle 1,.cycle
  24,.cycle 16,.cycle 10,.braid 0 0 0,.cycle 15,.cycle 12,.exposeCycle 1,.cycle 24,.cycle 13,.cycle
  7,.exposeCycle 1,.cycle 24,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 17,.cycle 10,.exposeCycle 1,.cycle
  24,.cycle 15,.cycle 11,.exposeCycle 1,.cycle 24,.cycle 14,.cycle 6,.exposeCycle 1,.cycle 24,.cycle
  19,.cycle 7,.exposeCycle 1,.cycle 24,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 17,.cycle 10,.exposeCycle
  1,.cycle 24,.cycle 15,.cycle 5,.exposeCycle 1,.cycle 24,.cycle 20,.cycle 6,.exposeCycle 1,.cycle
  24,.cycle 19,.cycle 7,.exposeCycle 1,.cycle 24,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 17,.cycle
  4,.cancel 0 0,.cycle 19,.cycle 3,.cancel 0 0,.cycle 18,.cycle 2,.cancel 0 0,.cycle 17,.cycle 1,.cancel 0
  0,.cycle 16,.cancel 0 0], .fixed 5 [.cycle 9,.cycle 1], .trim 14 false, .fixed 4 [.cycle 11,.braid 0 0
  0,.cycle 3,.insert 1 .negative,.cycle 13,.cycle 4,.exposeCycle 1,.cycle 15,.cycle 12,.cycle 2,.cancel 0
  0,.cycle 12,.cycle 3,.insert 2 .positive,.cycle 13,.cycle 1,.braid 0 0 0,.cycle 15,.cycle 4,.insert 1
  .positive,.cycle 14,.cycle 5,.braid 0 0 0,.cycle 13,.cycle 3,.exposeCycle 1,.cycle 17,.cycle
  15,.exposeCycle 1,.cycle 17,.cycle 1,.braid 0 0 0,.cycle 17], .fixed 4 [.cycle 17,.insert 3
  .positive,.cycle 1,.insert 2 .positive,.cycle 21,.cycle 3,.exposeCycle 1,.cycle 21,.cycle 19,.cycle
  2,.exposeCycle 1,.cycle 21,.cycle 20,.cycle 4,.cancel 0 0,.cycle 16,.cycle 3,.cancel 0 0,.cycle
  15,.cycle 4,.insert 0 .positive,.cycle 16,.cycle 2,.braid 0 0 0,.cycle 18,.cycle 5,.insert 2
  .negative,.cycle 17,.cycle 6,.insert 3 .negative,.cycle 18,.cycle 9,.exposeCycle 1,.cycle 23,.cycle
  15,.cycle 10,.exposeCycle 1,.cycle 23,.cycle 14,.cycle 8,.cancel 0 0,.cycle 14,.cycle 7,.cancel 0
  0,.cycle 13], .fixed 4 [.cycle 20,.insert 3 .positive,.cycle 2,.cycle 21,.insert 2 .positive,.cycle
  3,.cycle 22,.insert 1 .positive,.cycle 4,.cycle 23,.insert 0 .positive,.cycle 5,.cycle 24,.cycle
  23,.cancel 0 0,.cycle 3,.cycle 22,.cancel 0 0,.cycle 2,.cycle 21,.cancel 0 0,.cycle 1,.cycle 21,.insert
  1 .positive,.cycle 3,.cycle 22,.insert 0 .positive,.cycle 4,.cycle 23,.braid 0 0 0,.cycle 3,.cycle
  18,.braid 0 0 0,.cycle 8,.cycle 20,.exposeCycle 1,.cycle 25,.cycle 6,.cycle 21,.exposeCycle 1,.cycle
  25,.cycle 5,.cycle 17,.exposeCycle 1,.cycle 25,.cycle 9,.cycle 18,.braid 0 0 0,.cycle 8,.cycle
  20,.exposeCycle 1,.cycle 25,.cycle 6,.cycle 16,.exposeCycle 1,.cycle 25,.cycle 10,.cycle 17,.exposeCycle
  1,.cycle 25,.cycle 9,.cycle 18,.braid 0 0 0,.cycle 8,.cycle 15,.exposeCycle 1,.cycle 25,.cycle 11,.cycle
  16,.braid 0 0 0,.cycle 10,.cycle 18,.exposeCycle 1,.cycle 25,.cycle 8,.cycle 14,.braid 0 0 0,.cycle
  12,.cycle 16,.exposeCycle 1,.cycle 25,.cycle 10,.cycle 17,.exposeCycle 1,.cycle 25,.cycle 9,.cycle
  13,.exposeCycle 1,.cycle 25,.cycle 13,.cycle 14,.braid 0 0 0,.cycle 12,.cycle 16,.exposeCycle 1,.cycle
  25,.cycle 10,.cycle 12,.braid 0 0 0,.cycle 14,.cycle 14,.exposeCycle 1,.cycle 25,.cycle 12,.cycle
  15,.exposeCycle 1,.cycle 25,.cycle 11,.cycle 11,.exposeCycle 1,.cycle 25,.cycle 15,.cycle
  12,.exposeCycle 1,.cycle 25,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 13,.cycle 10,.cancel 0 0,.cycle
  14,.cycle 9,.cancel 0 0,.cycle 13,.cycle 8,.cancel 0 0,.cycle 12,.cycle 3,.cancel 0 0,.cycle 15,.cycle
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

end Jones.FourteenCrossing.Seven422222Replay4
