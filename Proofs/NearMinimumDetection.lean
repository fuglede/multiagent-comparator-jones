import Proofs.NearMinimumWidth
import Proofs.OuterJonesCoefficients
import Proofs.ThreeStrandBurauSpecialization

/-!
# Jones detection within two crossings of the minimum knot word length

The repeated indices lie in an interval of at most two generators.
Outer trimming preserves the Jones coefficients and the Markov class,
so detection through three strands applies.
-/

namespace Jones

/-- Trimming singleton generators outside an interval preserves the
defining normalized Jones coefficient function as well as the Markov class. -/
theorem jonesCoefficient_reduce_interval (word : BraidWord n)
    (start width : Nat) (fits : start + width ≤ n)
    (unique : ∀ i : Fin n, i.val < start ∨ start + width ≤ i.val →
      (word.map Crossing.index).count i = 1) :
    ∃ smaller : BraidWord width, MarkovEquivalent ⟨n, word⟩ ⟨width, smaller⟩ ∧
      jonesCoefficient ⟨n, word⟩ = jonesCoefficient ⟨width, smaller⟩ ∧
      smaller.length + (n-width) = word.length :=
  LeftDestabilization.reduce_interval_preserving
    (fun a b => jonesCoefficient a = jonesCoefficient b)
    (fun _ => rfl) (fun _ _ _ a b => a.trans b)
    (fun u v s => OuterJonesCoefficients.jonesCoefficient_insertOuter .left u v s)
    (fun u v s => OuterJonesCoefficients.jonesCoefficient_insertOuter .right u v s)
    word start width fits unique

private theorem interval_of_near_minimum_length (b : Braid) (knot : IsKnot b)
    (bound : b.word.length ≤ b.gaps + 2) :
    ∃ start width : Nat, width ≤ 2 ∧ start + width ≤ b.gaps ∧
      ∀ i : Fin b.gaps, i.val < start ∨ start + width ≤ i.val →
        (b.word.map Crossing.index).count i = 1 := by
  by_cases minimum : b.word.length = b.gaps
  · exact ⟨0, 0, by omega, by omega, fun i _ =>
      GeneratorRepetition.count_eq_one_of_length_eq_gaps b knot minimum i⟩
  · have lower := GeneratorRepetition.gaps_le_word_length b knot
    have skip := GeneratorRepetition.knot_length_ne_gaps_add_one b knot
    have length : b.word.length = b.gaps + 2 := by omega
    obtain ⟨start, width, shape, fits, once⟩ := knot_length_gaps_add_two_interval b knot length
    exact ⟨start, width, by omega, fits, once⟩

/-- Unit Jones implies Markov triviality for every knot word with at most
two crossings above its gap count, regardless of strand count or signs. -/
theorem isUnknot_of_jones_unit_of_length_le_gaps_add_two (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (bound : b.word.length ≤ b.gaps + 2) : IsUnknot b := by
  obtain ⟨start, width, small, fits, once⟩ := interval_of_near_minimum_length b knot bound
  obtain ⟨word, reduction, coefficient, _⟩ :=
    jonesCoefficient_reduce_interval b.word start width fits once
  exact reduction.trans (TL₃.detectsUnknot_of_gaps_le_two ⟨width, word⟩ small
    (coefficient.symm.trans unit))

end Jones
