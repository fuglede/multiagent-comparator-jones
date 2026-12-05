import Proofs.MatchingJonesEvaluation
import Proofs.MatchingTable5
import Proofs.MatchingTable6
import Proofs.SixExcessSignedCover

/-!
# Integer Jones pruning of the six-excess signed cover
-/

namespace Jones.OverlapPartition

open BoundaryMatchingTransfer

private def passesAtTwo : {n : Nat} → BraidWord n → Bool
  | 4, w => unitAtTwo Strands5.model w
  | 5, w => unitAtTwo Strands6.model w
  | _, _ => false

private theorem passesAtTwo_of_unit (b : Braid) (width : b.gaps = 4 ∨ b.gaps = 5)
    (unit : jonesCoefficient b = oneCoefficient) : passesAtTwo b.word = true := by
  obtain ⟨n,w⟩ := b
  rcases width with rfl | rfl
  · exact unitAtTwo_of_unit _ Strands5.vertical Strands5.closes_le Strands5.loops_le_one w unit
  · exact unitAtTwo_of_unit _ Strands6.vertical Strands6.closes_le Strands6.loops_le_one w unit

/-- The signed six-excess representatives that pass the integer Jones test. -/
def sixExcessWordsAtTwo (n : Nat) : List (BraidWord n) :=
  (sixExcessSignedWords n).filter passesAtTwo

/-- Exact evaluation filters the signed cover without increasing width. -/
theorem reduce_six_excess_to_words_at_two_with_width (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (length : b.word.length ≤ b.gaps+6) :
    IsUnknot b ∨ ∃ small : Braid, small.word ∈ sixExcessWordsAtTwo small.gaps ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot small) ∧ small.gaps ≤ b.gaps := by
  rcases reduce_six_excess_to_signed_words_with_width b knot unit length with solved |
    ⟨small,member,smallKnot,smallUnit,equiv,bounded⟩
  · exact .inl solved
  · have width := sixExcessSignedWords_width member
    have passed := passesAtTwo_of_unit small width smallUnit
    exact .inr ⟨small,List.mem_filter.mpr ⟨member,passed⟩,smallKnot,smallUnit,equiv,bounded⟩

/-- At crossing excess at most six, it suffices to decide the listed words
whose Jones polynomial evaluates to one at bracket parameter two. -/
theorem reduce_six_excess_to_words_at_two (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (length : b.word.length ≤ b.gaps+6) :
    IsUnknot b ∨ ∃ small : Braid, small.word ∈ sixExcessWordsAtTwo small.gaps ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot small) := by
  rcases reduce_six_excess_to_words_at_two_with_width b knot unit length with solved |
    ⟨small,member,smallKnot,smallUnit,equiv,_⟩
  · exact .inl solved
  · exact .inr ⟨small,member,smallKnot,smallUnit,equiv⟩

end Jones.OverlapPartition
