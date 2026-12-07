import Proofs.SingletonCollapseCounts
import Proofs.TwelveCrossingDetection

namespace Jones.TwelveCrossing

/-- Jones detects the unknot among knot closures with at most twelve
crossings at repeated generators, regardless of the total word length. -/
theorem detects_for_repeated_generator_count_le_twelve (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (shortCore : (SingletonCut.repeatedGeneratorCrossings b).length ≤ 12) : IsUnknot b := by
  obtain ⟨small, move, length⟩ := SingletonCut.collapse_all_singleton_generators b
  exact move.trans (detects_for_word_length_le_twelve small (length ▸ shortCore)
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

end Jones.TwelveCrossing
