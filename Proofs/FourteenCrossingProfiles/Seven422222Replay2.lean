import Proofs.FourteenCrossingProfileBatches
import Proofs.ArtinWordReversing

namespace Jones.FourteenCrossing.Seven422222Replay2

open SignedArtin

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩
def input : BraidWord 6 := [p 0, p 0, p 0, p 1, m 0, m 5, p 4, p 3, m 2, m 1, m 5, p 4, m 3, m 2]
private def conjugator : BraidWord 6 := [p 3, p 2, m 3, p 4, p 3, p 2, p 1, m 2, m 3, m 4, p 5, p 3, p 2, m 3, p 1, p 3, p 2, m 3, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 4, p 2, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, p 3, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 2, p 1, p 0, m 1, m 2, p 3]
private def seed : BraidWord 6 := [p 4, p 3, p 2, p 1, m 2, m 3, m 4, p 3, p 2, m 3, m 2, p 5, m 4, m 5, p 5, p 4, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 4, m 5, m 1, m 3, p 5, m 4, m 5, p 4, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m 5, p 4, p 2, p 1, m 2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem bridge : WordReversing.check 600 340 (conjugator ++ input ++ inverse conjugator) seed = true := by decide +kernel

private def edits : List BraidMarkovReplay.Edit := [
  .fixed 6 [.cycle 41,.braid 0 0 0,.cycle 1,.insert 4 .positive,.cycle 45,.cycle 2,.exposeCycle 1,.cycle
  45,.cycle 44,.cycle 7,.braid 0 0 0,.cycle 39,.cycle 6,.exposeCycle 1,.cycle 45,.cycle 40,.cycle
  5,.exposeCycle 1,.cycle 45,.cycle 41,.cycle 9,.exposeCycle 1,.cycle 45,.cycle 37,.cycle 10,.exposeCycle
  1,.cycle 45,.cycle 36,.cycle 4,.cancel 0 0,.cycle 40,.cycle 3,.cancel 0 0,.cycle 39,.cycle 3,.braid 0 0
  0,.cycle 39,.cycle 2,.cancel 0 0,.cycle 38,.cycle 3,.insert 4 .negative,.cycle 39,.cycle 4,.insert 1
  .positive,.cycle 40,.cycle 7,.exposeCycle 1,.cycle 43,.cycle 37,.cycle 6,.cancel 0 0,.cycle 36,.cycle
  5,.braid 0 0 0,.cycle 37,.cycle 3,.exposeCycle 1,.cycle 41,.cycle 39,.cycle 2,.exposeCycle 1,.cycle
  41,.cycle 40,.cycle 1,.exposeCycle 1,.cycle 41,.cycle 41,.cancel 0 0], .fixed 6 [.cycle 6,.cycle
  1,.braid 0 0 0,.cycle 39,.cancel 0 0], .fixed 6 [.cycle 5,.cycle 6], .trim 37 true, .fixed 5 [.cycle
  5,.cycle 31,.cancel 0 0,.cycle 4,.cycle 30,.cancel 0 0,.cycle 3,.cycle 29,.cancel 0 0,.cycle 2,.cycle
  28,.cancel 0 0,.cycle 1,.cycle 27,.cancel 0 0], .fixed 5 [.cycle 19,.braid 0 0 0], .fixed 5 [.cycle
  24,.cycle 2,.exposeCycle 1,.cycle 26,.cycle 25,.cycle 1,.exposeCycle 1,.cycle 26,.cycle 26,.exposeCycle
  1,.cycle 26], .fixed 5 [.cycle 1,.insert 0 .negative,.cycle 1,.exposeCycle 1,.cycle 28,.cycle 28,.cycle
  2,.exposeCycle 1,.cycle 28,.cycle 27,.cycle 3,.exposeCycle 1,.cycle 28,.cycle 26,.cycle 5,.braid 0 0
  0,.cycle 24,.cycle 6,.insert 3 .positive,.cycle 25,.cycle 7,.exposeCycle 1,.cycle 30,.cycle 24,.cycle
  4,.cancel 0 0,.cycle 25,.cycle 3,.cancel 0 0,.cycle 24,.cycle 4,.insert 2 .negative,.cycle 25,.cycle
  5,.insert 3 .negative,.cycle 26,.cycle 6,.insert 0 .positive,.cycle 27,.cycle 10,.exposeCycle 1,.cycle
  32,.cycle 23,.cycle 9,.exposeCycle 1,.cycle 32,.cycle 24,.cycle 8,.exposeCycle 1,.cycle 32,.cycle
  25,.cycle 7,.cancel 0 0,.cycle 24,.cycle 5,.exposeCycle 1,.cycle 30,.cycle 26,.cycle 4,.exposeCycle
  1,.cycle 30,.cycle 27,.exposeCycle 1,.cycle 30,.cycle 1,.exposeCycle 1,.cycle 30,.cycle 30,.cycle
  2,.braid 0 0 0,.cycle 29], .fixed 5 [.cycle 11,.cycle 2,.exposeCycle 1,.cycle 30,.cycle 29,.cycle
  1,.exposeCycle 1,.cycle 30,.cycle 30,.exposeCycle 1,.cycle 30], .fixed 5 [.cycle 5,.cycle 1,.braid 0 0
  0,.cycle 30], .fixed 5 [.cycle 30,.exposeCycle 1,.cycle 30], .fixed 5 [.cycle 28,.cycle 2,.cancel 0
  0,.cycle 27], .fixed 5 [.cycle 27,.exposeCycle 1,.cycle 28], .fixed 5 [.cycle 1,.exposeCycle 1,.cycle
  28], .fixed 5 [.cycle 1,.insert 3 .negative], .fixed 5 [.cycle 1,.cycle 1,.braid 0 0 0,.cycle 30,.cancel
  0 0], .fixed 5 [.cycle 1,.cycle 1,.braid 0 0 0,.cycle 28,.cancel 0 0], .fixed 5 [.cycle 24], .fixed 5
  [.cycle 2,.insert 4 .negative,.cycle 27], .fixed 5 [.cycle 3,.exposeCycle 1,.cycle 28], .fixed 5 [.cycle
  26], .fixed 5 [.cycle 4,.cancel 0 0], .fixed 5 [.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 26,.cycle
  25,.cycle 3,.exposeCycle 1,.cycle 26,.cycle 24,.cycle 4,.exposeCycle 1,.cycle 26,.cycle 23,.cycle
  5,.exposeCycle 1,.cycle 26,.cycle 22,.cycle 6,.exposeCycle 1,.cycle 26,.cycle 21,.cycle 7,.braid 0 0
  0,.cycle 20], .fixed 5 [.cycle 26,.exposeCycle 1,.cycle 26,.cycle 1,.braid 0 0 0,.cycle 26,.cycle
  3,.exposeCycle 1,.cycle 26,.cycle 24,.cycle 4,.exposeCycle 1,.cycle 26,.cycle 23,.cycle 5,.exposeCycle
  1,.cycle 26,.cycle 22,.cycle 6,.braid 0 0 0,.cycle 21,.cycle 8,.exposeCycle 1,.cycle 26,.cycle 19],
  .fixed 5 [.cycle 24,.insert 0 .negative,.cycle 1,.insert 1 .negative,.cycle 30,.cycle 3,.exposeCycle
  1,.cycle 30,.cycle 28,.cycle 4,.exposeCycle 1,.cycle 30,.cycle 27,.cycle 5,.exposeCycle 1,.cycle
  30,.cycle 26,.cycle 2,.exposeCycle 1,.cycle 30,.cycle 29,.cycle 3,.exposeCycle 1,.cycle 30,.cycle
  28,.cycle 4,.exposeCycle 1,.cycle 30,.cycle 27,.cycle 10,.braid 0 0 0,.cycle 21,.cycle 9,.exposeCycle
  1,.cycle 30,.cycle 22,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 10,.braid 0 0 0,.cycle
  21,.cycle 8,.exposeCycle 1,.cycle 30,.cycle 23,.cycle 7,.exposeCycle 1,.cycle 30,.cycle 24,.cycle
  9,.exposeCycle 1,.cycle 30,.cycle 22,.cycle 8,.exposeCycle 1,.cycle 30,.cycle 23,.cycle 13,.exposeCycle
  1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 12,.exposeCycle 1,.cycle
  30,.cycle 19,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 6,.cancel 0 0,.cycle 23,.cycle
  5,.cancel 0 0,.cycle 22,.cycle 4,.cancel 0 0,.cycle 21,.cycle 3,.cancel 0 0,.cycle 20,.cycle 4,.insert 4
  .negative,.cycle 21,.cycle 5,.insert 1 .positive,.cycle 22,.cycle 6,.insert 0 .positive,.cycle 23,.cycle
  11,.exposeCycle 1,.cycle 28,.cycle 18,.cycle 10,.exposeCycle 1,.cycle 28,.cycle 19,.cycle 9,.exposeCycle
  1,.cycle 28,.cycle 20,.cycle 12,.exposeCycle 1,.cycle 28,.cycle 17,.cycle 11,.exposeCycle 1,.cycle
  28,.cycle 18,.cycle 10,.exposeCycle 1,.cycle 28,.cycle 19,.cycle 8,.cancel 0 0,.cycle 19,.cycle
  7,.cancel 0 0,.cycle 18,.cycle 3,.exposeCycle 1,.cycle 24,.cycle 22,.cycle 2,.cancel 0 0,.cycle
  21,.cycle 1,.braid 0 0 0,.cycle 22,.cycle 3,.exposeCycle 1,.cycle 22,.cycle 20,.exposeCycle 1,.cycle
  22,.cycle 1,.braid 0 0 0,.cycle 22], .fixed 5 [.cycle 5,.braid 0 0 0,.cycle 2], .trim 22 false, .fixed 4
  [.cycle 1,.cycle 20,.cancel 0 0], .fixed 4 [.cycle 20,.insert 0 .negative,.cycle 2,.cycle 21,.insert 1
  .negative,.cycle 3,.cycle 22,.insert 2 .negative,.cycle 4,.cycle 23,.insert 3 .negative,.cycle 5,.cycle
  24,.cycle 20,.braid 0 0 0,.cycle 8,.cycle 22,.exposeCycle 1,.cycle 27,.cycle 6,.cycle 19,.exposeCycle
  1,.cycle 27,.cycle 9,.cycle 20,.braid 0 0 0,.cycle 8,.cycle 23,.cancel 0 0,.cycle 3,.cycle 22,.cancel 0
  0,.cycle 2,.cycle 21,.cancel 0 0,.cycle 1,.cycle 21,.insert 2 .negative,.cycle 3,.cycle 22,.insert 3
  .negative,.cycle 4,.cycle 19,.insert 1 .negative,.cycle 9,.cycle 20,.insert 2 .negative,.cycle 10,.cycle
  21,.insert 3 .negative,.cycle 11,.cycle 17,.exposeCycle 1,.cycle 31,.cycle 15,.cycle 18,.exposeCycle
  1,.cycle 31,.cycle 14,.cycle 19,.braid 0 0 0,.cycle 13,.cycle 16,.exposeCycle 1,.cycle 31,.cycle
  16,.cycle 17,.braid 0 0 0,.cycle 15,.cycle 19,.exposeCycle 1,.cycle 31,.cycle 13,.cycle 15,.exposeCycle
  1,.cycle 31,.cycle 17,.cycle 16,.exposeCycle 1,.cycle 31,.cycle 16,.cycle 17,.braid 0 0 0,.cycle
  15,.cycle 10,.braid 0 0 0,.cycle 22,.cycle 12,.exposeCycle 1,.cycle 31,.cycle 20,.cycle 13,.exposeCycle
  1,.cycle 31,.cycle 19,.cycle 9,.exposeCycle 1,.cycle 31,.cycle 23,.cycle 8,.exposeCycle 1,.cycle
  31,.cycle 24,.cycle 10,.braid 0 0 0,.cycle 22,.cycle 12,.exposeCycle 1,.cycle 31,.cycle 20,.cycle
  9,.exposeCycle 1,.cycle 31,.cycle 23,.cycle 10,.braid 0 0 0,.cycle 22,.cycle 14,.cancel 0 0,.cycle
  16,.cycle 13,.cancel 0 0,.cycle 15,.cycle 12,.cancel 0 0,.cycle 14,.cycle 11,.cancel 0 0,.cycle
  13,.cycle 11,.insert 3 .negative,.cycle 15,.cycle 8,.insert 1 .negative,.cycle 20,.cycle 9,.insert 2
  .negative,.cycle 21,.cycle 10,.insert 3 .negative,.cycle 22,.cycle 6,.exposeCycle 1,.cycle 31,.cycle
  26,.cycle 7,.exposeCycle 1,.cycle 31,.cycle 25,.cycle 8,.braid 0 0 0,.cycle 24,.cycle 5,.exposeCycle
  1,.cycle 31,.cycle 27,.cycle 6,.exposeCycle 1,.cycle 31,.cycle 26,.cycle 7,.braid 0 0 0,.cycle 25,.cycle
  4,.exposeCycle 1,.cycle 31,.cycle 28,.cycle 5,.braid 0 0 0,.cycle 27,.cycle 7,.exposeCycle 1,.cycle
  31,.cycle 25,.cycle 3,.cancel 0 0,.cycle 27,.cycle 2,.cancel 0 0,.cycle 26,.cycle 1,.cancel 0 0,.cycle
  25,.cancel 0 0,.cycle 24,.insert 0 .negative,.cycle 2,.cycle 25,.insert 1 .negative,.cycle 3,.cycle
  26,.insert 2 .negative,.cycle 4,.cycle 27,.insert 3 .negative,.cycle 5,.cycle 28,.cycle 27,.exposeCycle
  1,.cycle 31,.cycle 5,.cycle 28,.exposeCycle 1,.cycle 31,.cycle 4,.cycle 29,.braid 0 0 0,.cycle 3,.cycle
  26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 27,.braid 0 0 0,.cycle 5,.cycle 29,.exposeCycle 1,.cycle
  31,.cycle 3,.cycle 25,.exposeCycle 1,.cycle 31,.cycle 7,.cycle 26,.exposeCycle 1,.cycle 31,.cycle
  6,.cycle 27,.braid 0 0 0,.cycle 5,.cycle 20,.braid 0 0 0,.cycle 12,.cycle 22,.exposeCycle 1,.cycle
  31,.cycle 10,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 19,.exposeCycle 1,.cycle 31,.cycle
  13,.cycle 18,.exposeCycle 1,.cycle 31,.cycle 14,.cycle 20,.braid 0 0 0,.cycle 12,.cycle 22,.exposeCycle
  1,.cycle 31,.cycle 10,.cycle 19,.exposeCycle 1,.cycle 31,.cycle 13,.cycle 20,.braid 0 0 0,.cycle
  12,.cycle 24,.cancel 0 0,.cycle 6,.cycle 23,.cancel 0 0,.cycle 5,.cycle 22,.cancel 0 0,.cycle 4,.cycle
  17,.exposeCycle 1,.cycle 25,.cycle 9,.cycle 18,.braid 0 0 0,.cycle 8,.cycle 20,.exposeCycle 1,.cycle
  25,.cycle 6,.cycle 16,.braid 0 0 0,.cycle 10,.cycle 18,.exposeCycle 1,.cycle 25,.cycle 8,.cycle
  19,.exposeCycle 1,.cycle 25,.cycle 7,.cycle 15,.exposeCycle 1,.cycle 25,.cycle 11,.cycle 16,.braid 0 0
  0,.cycle 10,.cycle 18,.exposeCycle 1,.cycle 25,.cycle 8,.cycle 14,.exposeCycle 1,.cycle 25,.cycle
  12,.cycle 15,.exposeCycle 1,.cycle 25,.cycle 11,.cycle 16,.braid 0 0 0,.cycle 10,.cycle 9,.braid 0 0
  0,.cycle 17,.cycle 11,.exposeCycle 1,.cycle 25,.cycle 15,.cycle 12,.exposeCycle 1,.cycle 25,.cycle
  14,.cycle 8,.exposeCycle 1,.cycle 25,.cycle 18,.cycle 7,.exposeCycle 1,.cycle 25,.cycle 19,.cycle
  9,.braid 0 0 0,.cycle 17,.cycle 11,.exposeCycle 1,.cycle 25,.cycle 15,.cycle 8,.exposeCycle 1,.cycle
  25,.cycle 18,.cycle 9,.braid 0 0 0,.cycle 17,.cycle 13,.cancel 0 0,.cycle 11,.cycle 12,.cancel 0
  0,.cycle 10,.cycle 11,.cancel 0 0,.cycle 9,.cycle 6,.exposeCycle 1,.cycle 19,.cycle 14,.cycle 7,.braid 0
  0 0,.cycle 13,.cycle 9,.exposeCycle 1,.cycle 19,.cycle 11,.cycle 5,.exposeCycle 1,.cycle 19,.cycle
  15,.cycle 6,.braid 0 0 0,.cycle 14,.cycle 8,.exposeCycle 1,.cycle 19,.cycle 12,.cycle 4,.braid 0 0
  0,.cycle 16,.cycle 6,.exposeCycle 1,.cycle 19,.cycle 14,.cycle 7,.exposeCycle 1,.cycle 19,.cycle
  13,.cycle 3,.cancel 0 0,.cycle 15,.cycle 2,.cancel 0 0,.cycle 14,.cycle 1,.cancel 0 0,.cycle 13,.cancel
  0 0]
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

end Jones.FourteenCrossing.Seven422222Replay2
