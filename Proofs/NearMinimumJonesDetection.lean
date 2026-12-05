import Proofs.LeftDestabilization
import Proofs.GeneratorRepetition
import Proofs.ThreeStrandBurauSpecialization

/-!
# Jones detection close to the minimum word length

A knot needs every gap generator. At two crossings above the gap
count the repeated generators occupy one gap or two adjacent gaps.
The remaining generators can be trimmed while preserving the full
Jones coefficient function, so the three-strand theorem applies.
-/

namespace Jones

/-- If the repeated generators fit in an interval of at most two gaps
and all other generators occur once, unit Jones coefficients imply an
unknot closure. -/
theorem detectsUnknot_of_singletons_outside_interval (w : BraidWord n) (start width : Nat)
    (fits : start + width ≤ n) (small : width ≤ 2)
    (once : ∀ i : Fin n, i.val < start ∨ start + width ≤ i.val →
      (w.map Crossing.index).count i = 1)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  obtain ⟨v, reduction, coefficients⟩ := LeftDestabilization.reduce_interval_with_jones w start width fits once
  exact reduction.trans (TL₃.detectsUnknot_of_gaps_le_two ⟨width,v⟩ small (coefficients.symm.trans unit))

/-- The Jones coefficient function detects the unknot for knot words with
at most two crossings beyond their gap count, at any braid width. -/
theorem detectsUnknot_of_length_le_gaps_add_two (b : Braid) (knot : IsKnot b)
    (length : b.word.length ≤ b.gaps + 2)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  obtain ⟨gaps,w⟩ := b
  let b : Braid := ⟨gaps,w⟩
  change w.length ≤ gaps + 2 at length
  obtain ⟨extra, total, counts⟩ := GeneratorRepetition.extra_indices b knot
  change w.length = gaps + extra.length at total
  by_cases minimum : w.length = gaps
  · have empty : extra = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst extra
    apply detectsUnknot_of_singletons_outside_interval w 0 0 (by omega) (by omega) _ unit
    intro i _
    simpa [b] using counts i
  · have notOne : w.length ≠ gaps + 1 := GeneratorRepetition.knot_length_ne_gaps_add_one b knot
    have two : w.length = gaps + 2 := by omega
    rcases GeneratorRepetition.multiplicities_of_knot_length_gaps_add_two b knot two with
      ⟨i, counts⟩ | ⟨i, j, adjacent, counts⟩
    · have fits : i.val + 1 ≤ gaps := i.isLt
      apply detectsUnknot_of_singletons_outside_interval w i.val 1 fits (by decide) _ unit
      intro k outside
      have ne : k ≠ i := fun h => by subst k; omega
      simpa [b, ne] using counts k
    · let start := min i.val j.val
      have hi := i.isLt
      have hj := j.isLt
      change i.val < gaps at hi
      change j.val < gaps at hj
      have fits : start + 2 ≤ gaps := by dsimp [start]; omega
      apply detectsUnknot_of_singletons_outside_interval w start 2 fits (by decide) _ unit
      intro k outside
      have nei : k ≠ i := fun h => by subst k; dsimp [start] at outside; omega
      have nej : k ≠ j := fun h => by subst k; dsimp [start] at outside; omega
      simpa [b, nei, nej] using counts k

end Jones
