import Proofs.SixExcessMatchingPruning
import Proofs.SixExcessMarkovCertificates

/-!
# The finite trace coverage condition for six-excess detection
-/

namespace Jones.SixExcessMarkov

open OverlapPartition

private theorem width_at_two {w : BraidWord n} (member : w ∈ sixExcessWordsAtTwo n) :
    n = 4 ∨ n = 5 :=
  sixExcessSignedWords_width (List.mem_filter.mp member).1

private theorem detects_width_at_most_five
    (covered : sixExcessWordsAtTwo 4 ⊆ recordedFour) (b : Braid)
    (width : b.gaps ≤ 4) (length : b.word.length ≤ b.gaps+6)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  rcases reduce_six_excess_to_words_at_two_with_width b knot unit length with solved |
    ⟨⟨n,w⟩,member,smallKnot,smallUnit,equiv,bounded⟩
  · exact solved
  have dims := width_at_two member
  change n ≤ b.gaps at bounded
  change n = 4 ∨ n = 5 at dims
  rcases dims with rfl | rfl
  · exact equiv.mpr (detects_recorded_four (covered member) smallKnot smallUnit)
  · omega

/-- Inclusion of the two trace candidate lists in the replay tables
is sufficient for detection at crossing excess at most six. -/
theorem detects_excess_le_six_of_recorded
    (coveredFour : sixExcessWordsAtTwo 4 ⊆ recordedFour)
    (coveredFive : sixExcessWordsAtTwo 5 ⊆ recordedFive)
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps+6) : IsUnknot b := by
  rcases reduce_six_excess_to_words_at_two b knot unit length with solved |
    ⟨⟨n,w⟩,member,smallKnot,smallUnit,equiv⟩
  · exact solved
  rcases width_at_two member with rfl | rfl
  · exact equiv.mpr (detects_recorded_four (coveredFour member) smallKnot smallUnit)
  · rcases reduces_recorded_five (coveredFive member) smallKnot smallUnit with solved |
      ⟨v,move,short,vKnot,vUnit⟩
    · exact equiv.mpr solved
    · exact equiv.mpr (move.trans (detects_width_at_most_five coveredFour ⟨4,v⟩
        (Nat.le_refl 4) short vKnot vUnit))

/-- The two finite coverage checks still needed for unconditional
six-excess detection. -/
def coversFour : Bool := (sixExcessWordsAtTwo 4).all recordedFour.contains

def coversFive : Bool := (sixExcessWordsAtTwo 5).all recordedFive.contains

theorem detects_excess_le_six_of_coverage
    (four : coversFour = true) (five : coversFive = true)
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps+6) : IsUnknot b := by
  apply detects_excess_le_six_of_recorded _ _ b knot unit length
  · intro w member
    exact List.contains_iff_mem.mp (List.all_eq_true.mp four w member)
  · intro w member
    exact List.contains_iff_mem.mp (List.all_eq_true.mp five w member)

end Jones.SixExcessMarkov
