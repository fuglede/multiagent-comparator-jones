import Proofs.FourStrandUnitConstraints
import Proofs.FourStrandElevenDetection
import Proofs.BraidMirror
import Proofs.ThreeStrandDetection

/-!
# Four-strand knot words with at most three crossings of one sign

The Laurent trace bounds convert a bound on either sign count into the
eleven-crossing detection theorem, independently of the original word length.
-/

namespace Jones.TL₄

private theorem negativeCrossingCount_mirror (w : BraidWord 3) :
    negativeCrossingCount (w.map Crossing.mirror) = positiveCrossingCount w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have sign : (c.mirror.sign == .negative) = (c.sign == .positive) := by
      cases h : c.sign <;> simp [Crossing.mirror, h, Sign.flip] <;> decide +kernel
    simp only [negativeCrossingCount, positiveCrossingCount,
      List.map_cons, List.countP_cons, sign] at ih ⊢
    rw [ih]

/-- A four-strand knot closure of a word with at most three positive or at
most three negative crossings is unknotted if its Jones polynomial is one. -/
theorem detects_for_four_strands_of_at_most_three_of_one_sign
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (few : positiveCrossingCount w ≤ 3 ∨ negativeCrossingCount w ≤ 3) : IsUnknot ⟨3,w⟩ := by
  rcases few with positive | negative
  · let b : Braid := ⟨3,w⟩
    have mirrorKnot : IsKnot b.mirror := by
      rw [CoxeterBraid.isKnot_iff_closureCount, Braid.indices_mirror]
      exact (CoxeterBraid.isKnot_iff_closureCount b).mp knot
    have mirrorUnit : jonesCoefficient b.mirror = oneCoefficient := by
      funext e
      rw [show jonesCoefficient b.mirror e = jonesCoefficient b (-e) from
        ThreeStrand.jonesCoefficient_mirror w e]
      simp [b,unit,oneCoefficient]
    have mirrorCount : negativeCrossingCount b.mirror.word ≤ 3 := by
      change negativeCrossingCount (w.map Crossing.mirror) ≤ 3
      rwa [negativeCrossingCount_mirror]
    have short := unitJones_length_le_eleven_of_negativeCrossingCount_le_three
      b.mirror.word mirrorKnot mirrorUnit mirrorCount
    exact (isUnknot_mirror_iff b).mp
      (FourStrandEleven.detects_for_word_length_le_eleven b.mirror short mirrorKnot mirrorUnit)
  · exact FourStrandEleven.detects_for_word_length_le_eleven ⟨3,w⟩
      (unitJones_length_le_eleven_of_negativeCrossingCount_le_three w knot unit negative) knot unit

end Jones.TL₄
