import Proofs.LeftDestabilization
import Proofs.GeneratorRepetition

namespace Jones

/-- The repeated generators of a knot two crossings above the gap count
lie in an interval of one or two consecutive positions. -/
theorem knot_length_gaps_add_two_interval (b : Braid) (knot : IsKnot b)
    (length : b.word.length = b.gaps + 2) :
    ∃ start width : Nat, (width = 1 ∨ width = 2) ∧ start + width ≤ b.gaps ∧
      ∀ i : Fin b.gaps, i.val < start ∨ start + width ≤ i.val →
        (b.word.map Crossing.index).count i = 1 := by
  obtain ⟨gaps, w⟩ := b
  classical
  rcases GeneratorRepetition.multiplicities_of_knot_length_gaps_add_two ⟨gaps, w⟩ knot length with
    ⟨i, counts⟩ | ⟨i, j, adjacent, counts⟩
  · have fits : i.val + 1 ≤ gaps := i.isLt
    have once (k : Fin gaps) (outside : k.val < i.val ∨ i.val + 1 ≤ k.val) :
        (w.map Crossing.index).count k = 1 := by
      have ne : k ≠ i := fun h => by subst k; omega
      simpa [ne] using counts k
    exact ⟨i.val, 1, .inl rfl, fits, once⟩
  · let start := min i.val j.val
    have hi := i.isLt
    have hj := j.isLt
    change i.val < gaps at hi
    change j.val < gaps at hj
    have fits : start + 2 ≤ gaps := by dsimp [start]; omega
    have once (k : Fin gaps) (outside : k.val < start ∨ start + 2 ≤ k.val) :
        (w.map Crossing.index).count k = 1 := by
      have nei : k ≠ i := fun h => by subst k; dsimp [start] at outside; omega
      have nej : k ≠ j := fun h => by subst k; dsimp [start] at outside; omega
      simpa [nei, nej] using counts k
    exact ⟨start, 2, .inr rfl, fits, once⟩

/-- A knot word with two crossings above the gap count represents a
closure with a Markov-equivalent braid on at most three strands and
with the same excess of crossings over gaps. -/
theorem knot_length_gaps_add_two_reduces_to_three (b : Braid) (knot : IsKnot b)
    (length : b.word.length = b.gaps + 2) :
    ∃ smaller : Braid, (smaller.gaps = 1 ∨ smaller.gaps = 2) ∧
      smaller.word.length = smaller.gaps + 2 ∧ MarkovEquivalent b smaller := by
  obtain ⟨start, width, shape, fits, once⟩ := knot_length_gaps_add_two_interval b knot length
  obtain ⟨word, reduction, kept⟩ :=
    LeftDestabilization.reduce_interval_with_length b.word start width fits once
  refine ⟨⟨width, word⟩, shape, ?_, reduction⟩
  change word.length = width + 2
  omega

end Jones
