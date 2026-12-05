import Proofs.SingletonWidthReduction
import Proofs.ThreeStrandBurauSpecialization

/-!
# Reduction of the four-excess family

The singleton reduction leaves only two finite families above the
three-strand detection range.
-/

namespace Jones.SingletonCut

/-- The two remaining multiplicity families after singleton collapse
among knots at most four crossings above the gap count. -/
def fourExcessCore (b : Braid) : Prop :=
  (b.gaps = 3 ∧ b.word.length = 7 ∧ ∃ i : Fin b.gaps,
    ∀ j : Fin b.gaps, (b.word.map Crossing.index).count j = if i = j then 3 else 2) ∨
  (b.gaps = 4 ∧ b.word.length = 8 ∧
    ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i = 2)

/-- A knot word at most four crossings above its gap count has a
representative with no singleton generators. Above three strands,
the only remaining width and length pairs are four strands and seven
crossings, or five strands and eight crossings. -/
theorem four_excess_cases_bounded (b : Braid) (knot : IsKnot b)
    (length : b.word.length ≤ b.gaps+4) :
    ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧ small.gaps ≤ b.gaps ∧
      (small.gaps ≤ 2 ∨ fourExcessCore small) := by
  obtain ⟨small,move,smallKnot,narrower,bound,slack,repeated⟩ := reduce_width_by_excess b knot
  refine ⟨small,move,smallKnot,narrower,?_⟩
  have widths : small.gaps ≤ 4 := by omega
  have shorter : small.word.length ≤ small.gaps+4 := by omega
  obtain ⟨residual, size, counts⟩ := GeneratorRepetition.extra_indices_after_two small smallKnot (fun i eq => by
    have := repeated i
    omega)
  have parity := ClosurePermutation.word_length_parity_of_isKnot small smallKnot
  have casesWidths :
      small.gaps ≤ 2 ∨ (small.gaps = 3 ∧ small.word.length = 7) ∨
        (small.gaps = 4 ∧ small.word.length = 8) := by omega
  rcases casesWidths with smallWidth | ⟨gaps,len⟩ | ⟨gaps,len⟩
  · exact .inl smallWidth
  · have one : residual.length = 1 := by omega
    obtain ⟨extra,rfl⟩ := List.length_eq_one_iff.mp one
    refine .inr (.inl ⟨gaps,len,extra,?_⟩)
    intro i
    simp only [counts, List.count_singleton, beq_iff_eq]
    split <;> rfl
  · have empty : residual = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [empty] at counts
    exact .inr (.inr ⟨gaps,len,counts⟩)

/-- The two remaining multiplicity families exhaust the cases above
three strands at crossing excess at most four. -/
theorem four_excess_cases (b : Braid) (knot : IsKnot b)
    (length : b.word.length ≤ b.gaps+4) :
    ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
      (small.gaps ≤ 2 ∨ fourExcessCore small) := by
  obtain ⟨small,move,smallKnot,_,casesWidths⟩ := four_excess_cases_bounded b knot length
  exact ⟨small,move,smallKnot,casesWidths⟩

/-- Detection with excess at most four is equivalent to detection in
the two remaining families after singleton collapse. -/
theorem detects_four_excess_iff :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      b.word.length ≤ b.gaps+4 → IsUnknot b) ↔
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      fourExcessCore b → IsUnknot b) := by
  constructor
  · intro detect b knot unit shape
    exact detect b knot unit (by rcases shape with ⟨gaps,length,_⟩ | ⟨gaps,length,_⟩ <;> omega)
  · intro cores b knot unit length
    obtain ⟨small,move,smallKnot,casesWidths⟩ := four_excess_cases b knot length
    have smallUnit := (jonesCoefficient_markov move).symm.trans unit
    rcases casesWidths with smallWidth | shape
    · exact move.trans (TL₃.detectsUnknot_of_gaps_le_two small smallWidth smallUnit)
    · exact move.trans (cores small smallKnot smallUnit shape)

end Jones.SingletonCut
