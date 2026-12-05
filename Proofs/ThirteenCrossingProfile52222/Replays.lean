import Proofs.ThirteenCrossingProfileBatches
import Proofs.BraidMarkovReplay

/-! The signed residuals of the six-strand profile `[5,2,2,2,2]`. -/

namespace Jones.ThirteenCrossing.Profile52222

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def base : BraidWord 5 :=
  [p 0,p 0,p 0,p 0,m 1,m 0,p 4,m 3,m 2,m 1,p 4,m 3,m 2]

private def second : BraidWord 5 :=
  [p 0,p 0,p 0,p 0,m 1,m 0,m 3,m 2,m 1,p 4,m 3,m 2,p 4]

private def third : BraidWord 5 :=
  [p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,m 2,p 4,m 3]

private def fourth : BraidWord 5 :=
  [p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,p 4,m 3,p 4]

private def replayClass : List (BraidWord 5) := [base,second,third,fourth]

def knownResidual (w : BraidWord 5) : Bool := decide (w ∈ replayClass)

private theorem base_to_second : MarkovEquivalent ⟨5,base⟩ ⟨5,second⟩ :=
  BraidReduction.check_sound (edits := [.exposeCycle 6]) (by decide +kernel)

private theorem second_to_third : MarkovEquivalent ⟨5,second⟩ ⟨5,third⟩ :=
  BraidReduction.check_sound (edits := [.exposeCycle 6]) (by decide +kernel)

private theorem third_to_fourth : MarkovEquivalent ⟨5,third⟩ ⟨5,fourth⟩ :=
  BraidReduction.check_sound (edits := [.exposeCycle 8]) (by decide +kernel)

private def shortenEdits : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3,.braid 0 0 0],
   .fixed 5 [.cycle 12,.braid 0 0 0],
   .fixed 5 [.cycle 12,.braid 0 0 0],
   .fixed 5 [.cycle 12,.braid 0 0 0],
   .trim 1 true]

private theorem base_shortens : ∃ small : Braid, MarkovEquivalent ⟨5,base⟩ small ∧ small.word.length ≤ 12 := by
  have checked : BraidMarkovReplay.checkTo ⟨5,base⟩ (fun b => decide (b.word.length ≤ 12)) shortenEdits = true :=
    by decide +kernel
  obtain ⟨small,move,size⟩ := BraidMarkovReplay.checkTo_sound checked
  exact ⟨small,move,of_decide_eq_true size⟩

theorem knownResidual_sound (w : BraidWord 5) (accepted : knownResidual w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  have path : MarkovEquivalent ⟨5,base⟩ ⟨5,w⟩ := by
    have member : w ∈ replayClass := of_decide_eq_true accepted
    simp only [replayClass,List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact .refl _
    · exact base_to_second
    · exact base_to_second.trans second_to_third
    · exact base_to_second.trans (second_to_third.trans third_to_fourth)
  obtain ⟨small,shorten,size⟩ := base_shortens
  have move := path.symm.trans shorten
  exact move.trans (TwelveCrossing.detects_for_word_length_le_twelve small size
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

end Jones.ThirteenCrossing.Profile52222
