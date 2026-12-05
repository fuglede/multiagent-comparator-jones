import Proofs.FiveStrandAdequacy
import Proofs.FourStrandSevenCrossings

namespace Jones

/-- Unit Jones coefficients detect the unknot for knot braids with at most
four crossings beyond the gap count, at any braid width. -/
theorem detectsUnknot_of_length_le_gaps_add_four (b : Braid) (knot : IsKnot b)
    (length : b.word.length ≤ b.gaps + 4)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  have detect := BoundaryDouble.detects_four_excess_iff_four_strands.mpr (by
    intro core coreKnot coreUnit gaps shape
    have short : core.word.length ≤ 7 := by
      rcases shape with ⟨_,len,_⟩ | ⟨five,_,_⟩
      · omega
      · omega
    obtain ⟨n,w⟩ := core
    change n = 3 at gaps
    subst n
    exact FourStrandSevenCrossings.detects_for_four_strands_length_le_seven w short coreKnot coreUnit)
  exact detect b knot unit length

end Jones
