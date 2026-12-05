import Proofs.ThirteenCrossingProfileBatches
import Proofs.BraidMarkovReplay
import Proofs.BoundaryPowerReduction

/-! Check a list of explicit shortenings independently of signed cover enumeration. -/

namespace Jones.ThirteenCrossing

abbrev ShorteningTable (n : Nat) := List (BraidWord n × List BraidMarkovReplay.Edit)

/-- Every listed replay ends at a word within the verified twelve-crossing bound. -/
def checkShorteningTable (table : ShorteningTable n) : Bool :=
  table.all fun (w, edits) =>
    BraidMarkovReplay.checkTo ⟨n,w⟩ (fun b => decide (b.word.length ≤ 12)) edits

/-- The signed enumeration only needs to check membership in the replay table. -/
def listedShortening (table : ShorteningTable n) (w : BraidWord n) : Bool :=
  decide (w ∈ table.map Prod.fst)

theorem listedShortening_sound (table : ShorteningTable n) (checked : checkShorteningTable table = true)
    (w : BraidWord n) (accepted : listedShortening table w = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  have member : w ∈ table.map Prod.fst := of_decide_eq_true accepted
  obtain ⟨⟨word,edits⟩,listed,rfl⟩ := List.mem_map.mp member
  have replay := List.all_eq_true.mp checked (word,edits) listed
  obtain ⟨small,move,size⟩ := BraidMarkovReplay.checkTo_sound replay
  exact move.trans (TwelveCrossing.detects_for_word_length_le_twelve small (of_decide_eq_true size)
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

/-- Apply the signed block rule to a word within the thirteen-crossing bound. -/
def powerShortens (w : BraidWord n) : Bool :=
  decide (w.length ≤ 13) && BoundaryPower.cyclicCheck w

theorem powerShortens_sound (w : BraidWord n) (checked : powerShortens w = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  obtain ⟨length,pattern⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨small,size,move⟩ := BoundaryPower.cyclicCheck_sound w pattern
  have limit : w.length ≤ 13 := of_decide_eq_true length
  exact move.trans (TwelveCrossing.detects_for_word_length_le_twelve small (by omega)
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

private def commutingSpan (w : BraidWord n) : Nat :=
  match w with
  | [] => 0
  | first :: tail =>
    (tail.takeWhile fun c =>
      first.index.val+1 < c.index.val || c.index.val+1 < first.index.val).length

/-- Try cancelling each crossing with the first crossing after its commuting span,
including spans that cross the cyclic seam. -/
def cyclicCancelShortens (w : BraidWord n) : Bool :=
  (List.range w.length).any fun cut =>
    let span := commutingSpan (w.drop cut ++ w.take cut)
    BraidReduction.checkTo w (fun v => decide (v.length ≤ 12)) [.cycle cut,.cancel 0 span]

theorem cyclicCancelShortens_sound (w : BraidWord n) (checked : cyclicCancelShortens w = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  obtain ⟨_,_,replay⟩ := List.any_eq_true.mp checked
  obtain ⟨small,move,size⟩ := BraidReduction.checkTo_sound replay
  exact move.trans (TwelveCrossing.detects_for_word_length_le_twelve _ (of_decide_eq_true size)
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

end Jones.ThirteenCrossing
