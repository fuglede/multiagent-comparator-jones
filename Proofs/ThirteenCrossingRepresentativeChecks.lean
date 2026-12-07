import Proofs.ThirteenCrossingRemainingRepresentatives
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Representative0
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Representative1
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Representative6
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Representative8
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Representative10

/-! Knot closures and unit Jones coefficients for the final thirteen-crossing cases. -/

namespace Jones.ThirteenCrossing

open HintedProfiles

/-- Each outstanding representative has thirteen crossings and unit Jones. -/
theorem pendingRepresentative_checked (w : BraidWord 5) (listed : w ∈ pendingThirteenCrossingRepresentatives) :
    w.length = 13 ∧ IsKnot ⟨5,w⟩ ∧ jonesCoefficient ⟨5,w⟩ = oneCoefficient := by
  have checked : pendingThirteenCrossingRepresentatives.all checksRepresentative33232 = true := by
    simp only [pendingThirteenCrossingRepresentatives, List.all_cons, List.all_nil,
      representative33232_0_checked, representative33232_1_checked, representative33232_6_checked, representative33232_8_checked, representative33232_10_checked, Bool.and_self]
  exact checksRepresentative33232_sound w (List.all_eq_true.mp checked w listed)

/-- Thirteen-crossing detection is equivalent to the five outstanding unknot claims. -/
theorem detects_thirteen_iff_pending_representatives :
    (∀ b : Braid, b.word.length ≤ 13 → IsKnot b → jonesCoefficient b = oneCoefficient → IsUnknot b) ↔
      ∀ w ∈ pendingThirteenCrossingRepresentatives, IsUnknot ⟨5,w⟩ := by
  constructor
  · intro detect w listed
    obtain ⟨length,knot,unit⟩ := pendingRepresentative_checked w listed
    exact detect ⟨5,w⟩ (Nat.le_of_eq length) knot unit
  · intro finish b length knot unit
    rcases reduce_thirteen_to_pending_representatives b length knot unit with done |
      ⟨w,listed,_,_,equiv⟩
    · exact done
    · exact equiv.mpr (finish w listed)

end Jones.ThirteenCrossing
