import Proofs.SixExcessOverlap
import Proofs.NineCrossingDetection
import Proofs.SixStrandTripledGenerator

/-!
# Unseparated representatives at six excess crossings
-/

namespace Jones

open OverlapPartition

/-- In the six-excess problem the remaining representative can be
chosen on five or six strands with no singleton and no separated seam. -/
theorem reduce_six_excess_to_unseparated (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps + 6) :
    IsUnknot b ∨ ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ 4 ≤ small.gaps ∧ small.gaps ≤ 5 ∧
      small.word.length = small.gaps + 6 ∧
      (∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2) ∧
      ∀ split : Nat, 0 < split ∧ split < small.gaps → ¬ SeparatedAt split small.word := by
  rcases reduce_six_excess_to_five_or_six_strands b knot unit length with solved |
    ⟨mid,move,midKnot,midUnit,_,width,len,_⟩
  · exact .inl solved
  obtain ⟨small,reduce,smallKnot,smallUnit,smallWidth,smallLength,repeated,unseparated⟩ :=
    representative_without_singletons_or_separation mid midKnot midUnit width (by omega)
  by_cases few : small.gaps ≤ 3
  · exact .inl ((move.trans reduce).trans
      (detectsUnknot_of_word_length_le_nine small smallKnot smallUnit (by omega)))
  by_cases short : small.word.length ≤ small.gaps + 5
  · exact .inl ((move.trans reduce).trans (detectsUnknot_of_excess_le_five small smallKnot smallUnit short))
  exact .inr ⟨small,move.trans reduce,smallKnot,smallUnit,by omega,by omega,by omega,repeated,unseparated⟩

/-- The residual six-strand case has one leading crossing and two passes,
with sixty-four unsigned shapes. -/
theorem reduce_six_excess_to_five_or_two_passes (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps + 6) :
    IsUnknot b ∨
    (∃ w : BraidWord 4, MarkovEquivalent b ⟨4,w⟩ ∧ IsKnot ⟨4,w⟩ ∧
      jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ w.length = 10 ∧
      (∀ i : Fin 4, (w.map Crossing.index).count i ≥ 2) ∧
      ∀ split : Nat, 0 < split ∧ split < 4 → ¬ SeparatedAt split w) ∨
    ∃ (j : Fin 5) (s : Sign) (order : List (Fin 5)) (first last : Fin 5 → Sign),
      let word := ⟨j,s⟩ :: (AdjacentProjection.signedWord first order ++
        AdjacentProjection.signedWord last order)
      (j,order) ∈ AdjacentProjection.sixStrandPassShapes ∧ MarkovEquivalent b ⟨5,word⟩ ∧
        IsKnot ⟨5,word⟩ ∧ jonesCoefficient ⟨5,word⟩ = oneCoefficient := by
  rcases reduce_six_excess_to_unseparated b knot unit length with solved |
    ⟨⟨gaps,w⟩,move,smallKnot,smallUnit,lower,upper,len,repeated,unseparated⟩
  · exact .inl solved
  change 4 ≤ gaps at lower
  change gaps ≤ 5 at upper
  have dims : gaps = 4 ∨ gaps = 5 := by omega
  change w.length = gaps + 6 at len
  rcases dims with rfl | rfl
  · exact .inr (.inl ⟨w,move,smallKnot,smallUnit,len,repeated,unseparated⟩)
  · obtain ⟨j,s,order,first,last,listed,normalize⟩ :=
      AdjacentProjection.six_strand_one_crossing_and_two_passes w smallKnot len repeated unseparated
    exact .inr (.inr ⟨j,s,order,first,last,listed,move.trans normalize,
      SingletonCut.isKnot_of_markov normalize smallKnot,
      (jonesCoefficient_markov normalize).symm.trans smallUnit⟩)

end Jones
