import Proofs.ThirteenCrossingProfile22522.Candidates
import Proofs.BraidMarkovReplay

/-! Markov shortenings for the six signed residuals of `[2,2,5,2,2]`. -/

namespace Jones.ThirteenCrossing.Profile22522

private def path0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5,.cycle 2,.insert 2 .positive,.cycle 13,.braid 0 0 0],
   .fixed 5 [.cycle 3,.cancel 0 0],
   .fixed 5 [.cycle 3,.exposeCycle 1,.cycle 12],
   .fixed 5 [.exposeCycle 2,.braid 1 1 2,.cycle 2,.braid 0 1 1,.cycle 10,.braid 0 0 1],
   .exchange 1 5 true,
   .fixed 5 [.braid 0 0 0,.cycle 5,.cancel 0 7]]

private def path1 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3,.cycle 2,.insert 2 .negative,.cycle 13],
   .fixed 5 [.cycle 3,.cancel 0 0],
   .fixed 5 [.cycle 1,.exposeCycle 1,.cycle 12],
   .fixed 5 [.cycle 1,.cycle 2,.insert 2 .positive,.cycle 13,.braid 0 0 0],
   .fixed 5 [.cycle 3,.cancel 0 0],
   .fixed 5 [.cycle 8,.cycle 2,.insert 3 .positive,.cycle 13,.braid 0 0 0],
   .fixed 5 [.cycle 3,.cancel 0 0,.cycle 2,.insert 2 .positive,.cycle 13,.braid 0 0 0],
   .fixed 5 [.cycle 3,.cancel 0 0],
   .fixed 5 [.cycle 4,.braid 0 0 0,.cycle 6,.braid 0 0 0,.cycle 12,.exposeCycle 5,
     .cycle 12,.exposeCycle 2,.braid 1 1 2,.cycle 1,.braid 0 0 7],
   .trim 1 false]

private def path2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3,.braid 0 0 0,.cycle 11,.braid 0 0 0],
   .flype 12 2 3 true,
   .fixed 5 [.cycle 2,.exposeCycle 2,.cycle 1,.braid 0 0 7,.cycle 12,.braid 0 0 0],
   .trim 1 true]

private def path3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 7,.cycle 2,.insert 4 .negative,.cycle 13],
   .fixed 5 [.cycle 5,.cycle 2,.insert 4 .negative,.cycle 15],
   .fixed 5 [.cycle 11,.exposeCycle 1,.cycle 16,.cycle 1,.insert 3 .negative,
     .cycle 18,.cycle 2,.insert 4 .negative,.cycle 19],
   .fixed 5 [.cycle 3,.cycle 1,.braid 0 0 0,.cycle 20,.exposeCycle 1,
     .cycle 20,.cycle 4,.cancel 0 0,.cycle 15,.cycle 4,
     .insert 4 .positive,.cycle 17,.cycle 5,.insert 3 .positive,.cycle 18,
     .cycle 3,.exposeCycle 1,.cycle 22,.cycle 20,.cycle 1,
     .braid 0 0 0,.cycle 22,.cycle 3,.braid 0 0 0,.cycle 20,
     .cycle 2,.exposeCycle 1,.cycle 22,.cycle 21,.braid 0 0 0],
   .fixed 5 [.cycle 3,.cycle 1,.braid 0 0 0,.cycle 22,.cycle 3,
     .exposeCycle 1,.cycle 22,.cycle 20,.cycle 4,.cancel 0 0,
     .cycle 17,.exposeCycle 1,.cycle 20],
   .fixed 5 [.cycle 1,.cycle 2,.cancel 0 0,.cycle 17,.cycle 1,
     .cancel 0 0,.cycle 16,.cancel 0 0],
   .fixed 5 [.exposeCycle 1,.cycle 14],
   .fixed 5 [.cycle 1,.exposeCycle 1,.cycle 14],
   .fixed 5 [.cycle 1,.exposeCycle 1,.cycle 14],
   .fixed 5 [.cycle 1,.exposeCycle 1,.cycle 14],
   .fixed 5 [.cycle 1,.exposeCycle 1,.cycle 14],
   .fixed 5 [.cycle 1,.exposeCycle 1,.cycle 14],
   .fixed 5 [.cycle 1,.exposeCycle 1,.cycle 14],
   .fixed 5 [.cycle 1,.cycle 1,.braid 0 0 0,.cycle 14],
   .fixed 5 [.braid 0 0 0,.cycle 2],
   .trim 14 false,
   .fixed 4 [.cycle 1,.cycle 12,.cancel 0 0]]

private def path5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6,.insert 3 .negative],
   .fixed 5 [.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 11],
   .fixed 5 [.cycle 2,.cycle 2,.insert 4 .negative,.cycle 13],
   .fixed 5 [.cycle 4,.exposeCycle 1,.cycle 14],
   .fixed 5 [.cycle 10,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 11],
   .fixed 5 [.cycle 2],
   .flype 0 2 11 false,
   .fixed 5 [.cycle 13],
   .fixed 5 [.cycle 11,.cycle 2,.insert 4 .negative,.cycle 13],
   .fixed 5 [.cycle 3,.cancel 0 0],
   .fixed 5 [.cycle 8,.exposeCycle 1,.cycle 12],
   .fixed 5 [.cycle 12,.cycle 2,.insert 3 .positive,.cycle 13,.braid 0 0 0],
   .fixed 5 [.cycle 15,.insert 4 .positive,.cycle 2,.cycle 16,.insert 3 .positive,
     .cycle 3,.cycle 17,.insert 2 .positive,.cycle 4,.cycle 18,
     .insert 1 .positive,.cycle 5,.cycle 19,.insert 0 .positive,.cycle 6,
     .cycle 20,.cycle 19,.exposeCycle 1,.cycle 24,.cycle 6,
     .cycle 20,.braid 0 0 0,.cycle 5,.cycle 22,.exposeCycle 1,
     .cycle 24,.cycle 3,.cycle 23,.exposeCycle 1,.cycle 24,
     .cycle 2,.cycle 18,.exposeCycle 1,.cycle 24,.cycle 7,
     .cycle 19,.exposeCycle 1,.cycle 24,.cycle 6,.cycle 20,
     .braid 0 0 0,.cycle 5,.cycle 22,.exposeCycle 1,.cycle 24,
     .cycle 3,.cycle 17,.exposeCycle 1,.cycle 24,.cycle 8,
     .cycle 18,.braid 0 0 0,.cycle 7,.cycle 20,.exposeCycle 1,
     .cycle 24,.cycle 5,.cycle 21,.exposeCycle 1,.cycle 24,
     .cycle 4,.cycle 16,.exposeCycle 1,.cycle 24,.cycle 9,
     .cycle 17,.exposeCycle 1,.cycle 24,.cycle 8,.cycle 18,
     .exposeCycle 1,.cycle 24,.cycle 7,.cycle 19,.braid 0 0 0,
     .cycle 6,.cycle 15,.exposeCycle 1,.cycle 24,.cycle 10,
     .cycle 16,.exposeCycle 1,.cycle 24,.cycle 9,.cycle 17,
     .braid 0 0 0,.cycle 8,.cycle 19,.exposeCycle 1,.cycle 24,
     .cycle 6,.cycle 14,.exposeCycle 1,.cycle 24,.cycle 11,
     .cycle 15,.exposeCycle 1,.cycle 24,.cycle 10,.cycle 16,
     .exposeCycle 1,.cycle 24,.cycle 9,.cycle 17,.braid 0 0 0,
     .cycle 8,.cycle 13,.exposeCycle 1,.cycle 24,.cycle 12,
     .cycle 14,.braid 0 0 0,.cycle 11,.cycle 16,.exposeCycle 1,
     .cycle 24,.cycle 9,.cycle 17,.exposeCycle 1,.cycle 24,
     .cycle 8,.cycle 12,.cancel 0 0,.cycle 11,.cycle 16,
     .insert 3 .positive,.cycle 9,.cycle 17,.insert 2 .positive,.cycle 10,
     .cycle 18,.insert 1 .positive,.cycle 11,.cycle 15,.exposeCycle 1,
     .cycle 28,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 28,
     .cycle 13,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,
     .cycle 12,.braid 0 0 0,.cycle 17,.cycle 14,.braid 0 0 0,
     .cycle 15,.cycle 16,.braid 0 0 0,.cycle 13,.cycle 15,
     .exposeCycle 1,.cycle 28,.cycle 14,.cycle 13,.exposeCycle 1,
     .cycle 28,.cycle 16,.cycle 14,.exposeCycle 1,.cycle 28,
     .cycle 15,.cycle 9,.exposeCycle 1,.cycle 28,.cycle 20,
     .cycle 10,.braid 0 0 0,.cycle 19,.cycle 12,.exposeCycle 1,
     .cycle 28,.cycle 17,.cycle 13,.exposeCycle 1,.cycle 28,
     .cycle 16,.cycle 8,.braid 0 0 0,.cycle 21,.cycle 10,
     .exposeCycle 1,.cycle 28,.cycle 19,.cycle 11,.exposeCycle 1,
     .cycle 28,.cycle 18,.cycle 12,.exposeCycle 1,.cycle 28,
     .cycle 17,.cycle 7,.cancel 0 0,.cycle 20,.cycle 11,
     .insert 3 .positive,.cycle 18,.cycle 12,.insert 2 .positive,.cycle 19,
     .cycle 13,.insert 1 .positive,.cycle 20,.cycle 10,.exposeCycle 1,
     .cycle 32,.cycle 23,.cycle 11,.exposeCycle 1,.cycle 32,
     .cycle 22,.cycle 9,.exposeCycle 1,.cycle 32,.cycle 24,
     .cycle 7,.braid 0 0 0,.cycle 26,.cycle 9,.braid 0 0 0,
     .cycle 24,.cycle 11,.braid 0 0 0,.cycle 22,.cycle 10,
     .exposeCycle 1,.cycle 32,.cycle 23,.cycle 8,.exposeCycle 1,
     .cycle 32,.cycle 25,.cycle 9,.exposeCycle 1,.cycle 32,
     .cycle 24,.cycle 4,.cancel 0 0,.cycle 27,.cycle 3,
     .cancel 0 0,.cycle 26,.cycle 2,.cancel 0 0,.cycle 25,
     .cycle 1,.cancel 0 0,.cycle 24,.cancel 0 0,.cycle 7,
     .cycle 1],
   .trim 22 false,
   .fixed 4 [.cycle 22,.insert 0 .negative,.cycle 2,.cycle 23,.insert 1 .negative,
     .cycle 3,.cycle 24,.insert 2 .negative,.cycle 4,.cycle 25,
     .insert 3 .negative,.cycle 5,.cycle 26,.cycle 21,.braid 0 0 0,
     .cycle 9,.cycle 20,.exposeCycle 1,.cycle 29,.cycle 10,
     .cycle 19,.exposeCycle 1,.cycle 29,.cycle 11,.cycle 23,
     .exposeCycle 1,.cycle 29,.cycle 7,.cycle 21,.braid 0 0 0,
     .cycle 9,.cycle 20,.exposeCycle 1,.cycle 29,.cycle 10,
     .cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 23,
     .exposeCycle 1,.cycle 29,.cycle 7,.cycle 21,.braid 0 0 0,
     .cycle 9,.cycle 25,.cancel 0 0,.cycle 3,.cycle 24,
     .cancel 0 0,.cycle 2,.cycle 23,.cancel 0 0,.cycle 1,
     .cycle 22,.cancel 0 0,.cycle 22,.insert 3 .negative,.cycle 2,
     .cycle 18,.exposeCycle 1,.cycle 23,.cycle 6,.cycle 19,
     .exposeCycle 1,.cycle 23,.cycle 5,.cycle 20,.braid 0 0 0,
     .cycle 4,.cycle 17,.exposeCycle 1,.cycle 23,.cycle 7,
     .cycle 18,.braid 0 0 0,.cycle 6,.cycle 20,.exposeCycle 1,
     .cycle 23,.cycle 4,.cycle 16,.exposeCycle 1,.cycle 23,
     .cycle 8,.cycle 17,.exposeCycle 1,.cycle 23,.cycle 7,
     .cycle 18,.braid 0 0 0,.cycle 6,.cycle 15,.braid 0 0 0,
     .cycle 9,.cycle 17,.exposeCycle 1,.cycle 23,.cycle 7,
     .cycle 18,.exposeCycle 1,.cycle 23,.cycle 6,.cycle 14,
     .exposeCycle 1,.cycle 23,.cycle 10,.cycle 15,.braid 0 0 0,
     .cycle 9,.cycle 17,.exposeCycle 1,.cycle 23,.cycle 7,
     .cycle 13,.braid 0 0 0,.cycle 11,.cycle 15,.exposeCycle 1,
     .cycle 23,.cycle 9,.cycle 16,.exposeCycle 1,.cycle 23,
     .cycle 8,.cycle 12,.exposeCycle 1,.cycle 23,.cycle 12,
     .cycle 13,.exposeCycle 1,.cycle 23,.cycle 11,.cycle 14,
     .braid 0 0 0,.cycle 10,.cycle 7,.braid 0 0 0,.cycle 17,
     .cycle 6,.exposeCycle 1,.cycle 23,.cycle 18,.cycle 5,
     .exposeCycle 1,.cycle 23,.cycle 19,.cycle 9,.exposeCycle 1,
     .cycle 23,.cycle 15,.cycle 7,.braid 0 0 0,.cycle 17,
     .cycle 6,.exposeCycle 1,.cycle 23,.cycle 18,.cycle 10,
     .exposeCycle 1,.cycle 23,.cycle 14,.cycle 9,.exposeCycle 1,
     .cycle 23,.cycle 15,.cycle 7,.braid 0 0 0,.cycle 17,
     .cycle 11,.cancel 0 0,.cycle 11,.cycle 10,.cancel 0 0,
     .cycle 10,.cycle 9,.cancel 0 0,.cycle 9,.cycle 8,
     .cancel 0 0,.cycle 8,.cycle 8,.insert 3 .negative,.cycle 10,
     .cycle 4,.exposeCycle 1,.cycle 17,.cycle 14,.cycle 5,
     .exposeCycle 1,.cycle 17,.cycle 13,.cycle 6,.braid 0 0 0,
     .cycle 12,.cycle 3,.cancel 0 0,.cycle 13,.cycle 2,
     .cancel 0 0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 11,
     .cancel 0 0]]

private def replays : List (BraidWord 5 × List BraidMarkovReplay.Edit) :=
  [(residual0,path0),(residual1,path1),(residual2,path2),(residual3,path3),
   (residual4,path2),(residual5,path5)]

private def short (b : Braid) : Bool := decide (b.word.length ≤ 12)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem replays_checked :
    replays.all (fun (word,edits) => BraidMarkovReplay.checkTo ⟨5,word⟩ short edits) = true := by
  decide +kernel

theorem knownResidual_sound (w : BraidWord 5) (accepted : knownResidual w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  have member : w ∈ replays.map Prod.fst := of_decide_eq_true accepted
  obtain ⟨⟨word,edits⟩,listed,rfl⟩ := List.mem_map.mp member
  have checked := List.all_eq_true.mp replays_checked (word,edits) listed
  obtain ⟨small,move,size⟩ := BraidMarkovReplay.checkTo_sound checked
  exact move.trans (TwelveCrossing.detects_for_word_length_le_twelve small (of_decide_eq_true size)
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

end Jones.ThirteenCrossing.Profile22522
