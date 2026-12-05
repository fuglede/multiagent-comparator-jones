import Proofs.LeftDestabilization
import Proofs.GeneratorRepetition

namespace Jones

/-- A knot word with two crossings above the gap count represents a
closure with a Markov-equivalent braid on at most three strands and
with the same excess of crossings over gaps. -/
theorem knot_length_gaps_add_two_reduces_to_three (b : Braid) (knot : IsKnot b)
    (length : b.word.length = b.gaps + 2) :
    ∃ smaller : Braid, (smaller.gaps = 1 ∨ smaller.gaps = 2) ∧
      smaller.word.length = smaller.gaps + 2 ∧ MarkovEquivalent b smaller := by
  obtain ⟨gaps, w⟩ := b
  classical
  rcases GeneratorRepetition.multiplicities_of_knot_length_gaps_add_two ⟨gaps, w⟩ knot length with
    ⟨i, counts⟩ | ⟨i, j, adjacent, counts⟩
  · have fits : i.val + 1 ≤ gaps := i.isLt
    have once (k : Fin gaps) (outside : k.val < i.val ∨ i.val + 1 ≤ k.val) :
        (w.map Crossing.index).count k = 1 := by
      have ne : k ≠ i := fun h => by subst k; omega
      simpa [ne] using counts k
    obtain ⟨word, reduction, kept⟩ := LeftDestabilization.reduce_interval_with_length w i.val 1 fits once
    change w.length = gaps + 2 at length
    have bound := i.isLt
    exact ⟨⟨1, word⟩, .inl rfl, by
      change word.length = 1 + 2
      omega, reduction⟩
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
    obtain ⟨word, reduction, kept⟩ := LeftDestabilization.reduce_interval_with_length w start 2 fits once
    change w.length = gaps + 2 at length
    have bound : 2 ≤ gaps := by omega
    exact ⟨⟨2, word⟩, .inr rfl, by
      change word.length = 2 + 2
      omega, reduction⟩

end Jones
