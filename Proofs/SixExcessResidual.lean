import Proofs.SixExcessShortening5
import Proofs.SixExcessShortening6
import Proofs.BraidOrderSymmetry

/-!
# Four residual words at crossing excess six
-/

namespace Jones.OverlapPartition

open BoundaryMatchingTransfer

private theorem resolves_shortening (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (minimal : WidthMinimalAtSix b)
    (shortened : IsUnknot b ∨ ∃ small : Braid, MarkovEquivalent b small ∧
      small.gaps < b.gaps ∧ small.word.length ≤ small.gaps+6) : IsUnknot b := by
  rcases shortened with solved | ⟨small,move,width,length⟩
  · exact solved
  by_cases short : small.word.length ≤ small.gaps+5
  · exact move.trans (detectsUnknot_of_excess_le_five small
      (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit) short)
  · have lower := minimal small move (by omega)
    omega

/-- At crossing excess at most six, Jones detection reduces to the four
explicit six-strand exceptions. -/
theorem reduce_six_excess_to_four_exceptions (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (length : b.word.length ≤ b.gaps+6) :
    IsUnknot b ∨ ∃ w ∈ SixExcess6.exceptions, IsKnot ⟨5,w⟩ ∧
      jonesCoefficient ⟨5,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨5,w⟩) := by
  rcases reduce_six_excess_to_signed_words_minimal b knot unit length with solved |
    ⟨⟨n,w⟩,member,smallKnot,smallUnit,minimal,iffUnknot⟩
  · exact .inl solved
  rcases sixExcessSignedWords_width member with rfl | rfl
  · have passes := unitAtTwo_of_unit Strands5.model Strands5.vertical Strands5.closes_le
      Strands5.loops_le_one w smallUnit
    rcases SixExcess5.shorten_of_passes w member passes smallKnot smallUnit with bad | shortened
    · simp [SixExcess5.exceptions] at bad
    · exact .inl (iffUnknot.mpr (resolves_shortening _ smallKnot smallUnit minimal shortened))
  · have passes := unitAtTwo_of_unit Strands6.model Strands6.vertical Strands6.closes_le
      Strands6.loops_le_one w smallUnit
    rcases SixExcess6.shorten_of_passes w member passes smallKnot smallUnit with hard | shortened
    · exact .inr ⟨w,hard,smallKnot,smallUnit,iffUnknot⟩
    · exact .inl (iffUnknot.mpr (resolves_shortening _ smallKnot smallUnit minimal shortened))

/-- The first of the two residual braids, after removing symmetry duplicates. -/
def sixExcessExceptionA : Braid := ⟨5, SixExcess6.exceptions[0]!⟩

/-- The second of the two residual braids, after removing symmetry duplicates. -/
def sixExcessExceptionB : Braid := ⟨5, SixExcess6.exceptions[1]!⟩

theorem sixExcessExceptionA_isKnot : IsKnot sixExcessExceptionA := by
  apply (CoxeterBraid.isKnot_iff_closureCount _).mpr
  decide +kernel

theorem sixExcessExceptionB_isKnot : IsKnot sixExcessExceptionB := by
  apply (CoxeterBraid.isKnot_iff_closureCount _).mpr
  decide +kernel

private def symmetry (b : Braid) : Braid := BraidOrderSymmetry.reverseReflect b.mirror

private theorem symmetry_unknot (b : Braid) : IsUnknot (symmetry b) ↔ IsUnknot b :=
  (BraidOrderSymmetry.isUnknot_reverseReflect_iff _).trans (isUnknot_mirror_iff b)

private theorem exceptions_symmetry :
    SixExcess6.exceptions.map (fun w => (⟨5,w⟩ : Braid)) =
      [sixExcessExceptionA, sixExcessExceptionB, symmetry sixExcessExceptionA, symmetry sixExcessExceptionB] :=
  rfl

/-- Unit-Jones detection at crossing excess at most six follows from the
unknot tests for two explicit six-strand braids. -/
theorem detects_six_excess_of_two_exceptions
    (first : IsUnknot sixExcessExceptionA) (second : IsUnknot sixExcessExceptionB)
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps+6) : IsUnknot b := by
  rcases reduce_six_excess_to_four_exceptions b knot unit length with solved |
    ⟨w,member,_,_,equiv⟩
  · exact solved
  have listed : (⟨5,w⟩ : Braid) ∈ SixExcess6.exceptions.map (fun v => ⟨5,v⟩) :=
    List.mem_map_of_mem member
  rw [exceptions_symmetry] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  apply equiv.mpr
  rcases listed with same | same | same | same
  · exact same ▸ first
  · exact same ▸ second
  · exact same ▸ (symmetry_unknot _).mpr first
  · exact same ▸ (symmetry_unknot _).mpr second


end Jones.OverlapPartition
