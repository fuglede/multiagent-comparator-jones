import Proofs.AllLoopSingletonFactors
import Proofs.TwelveCrossingRepeatedGenerators

namespace Jones.Khovanov.Adequacy

/-- A unit-Jones knot with an all-loop corner and at most twelve
nonisolated crossings is the unknot, at any original braid width. -/
theorem detects_of_all_loops_with_nonisolated_count_le_twelve (b : Braid) (knot : IsKnot b)
    (base : Bool) (unit : jonesCoefficient b = oneCoefficient)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (shortCore : (cornerNonisolatedCrossings b base).length ≤ 12) : IsUnknot b := by
  apply TwelveCrossing.detects_for_repeated_generator_count_le_twelve b knot unit
  rw [← cornerNonisolatedCrossings_eq_repeatedGeneratorCrossings b base allLoops]
  exact shortCore

end Jones.Khovanov.Adequacy
