import Proofs.FourStrandNineCrossings
import Proofs.FourExcessDetection
import Proofs.SevenStrandCandidateUnknot

/-! Jones detection for braid words of length at most nine, and the
remaining widths for the six-excess problem. -/

namespace Jones

/-- Jones detects the unknot for closures of braid words with at most
nine crossings, with no bound on braid width. -/
theorem detectsUnknot_of_word_length_le_nine (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ 9) : IsUnknot b := by
  by_cases few : b.gaps ≤ 2
  · exact TL₃.detectsUnknot_of_gaps_le_two b few unit
  by_cases four : b.gaps = 3
  · obtain ⟨n,w⟩ := b
    change n = 3 at four
    subst n
    exact FourStrandNine.detects_for_four_strands_length_le_nine w length knot unit
  · exact detectsUnknot_of_excess_le_five b knot unit (by omega)

/-- At most six excess crossings reduce to an unknot or an exact
six-excess representative on five or six strands with no singletons. -/
theorem reduce_six_excess_to_five_or_six_strands (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (length : b.word.length ≤ b.gaps + 6) :
    IsUnknot b ∨ ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ 4 ≤ small.gaps ∧ small.gaps ≤ 5 ∧
      small.word.length = small.gaps + 6 ∧
      ∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2 := by
  rcases AdjacentProjection.reduce_six_excess_width b knot unit length with solved |
    ⟨small,move,smallKnot,smallUnit,minGaps,maxGaps,sameExcess,repeated⟩
  · exact .inl solved
  by_cases short : small.word.length ≤ small.gaps + 5
  · exact .inl (move.trans (detectsUnknot_of_excess_le_five small smallKnot smallUnit short))
  by_cases four : small.gaps = 3
  · exact .inl (move.trans (detectsUnknot_of_word_length_le_nine small smallKnot smallUnit (by omega)))
  · exact .inr ⟨small,move,smallKnot,smallUnit,by omega,maxGaps,by omega,repeated⟩

end Jones
