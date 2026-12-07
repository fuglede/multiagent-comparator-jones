import Proofs.FourteenCrossingFiveFrontier

namespace Jones.FourteenCrossing

theorem remainingFiveFrontierProfiles_eq_nil : remainingFiveFrontierProfiles = [] := by
  decide +kernel

/-- A knot presented by a braid word with at most fourteen crossings
and with Jones polynomial one is the unknot. -/
theorem detects_through_fourteen (b : Braid) (length : b.word.length ≤ 14)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  apply detects_through_fourteen_of_five_frontier _ b length knot unit
  intro w listed
  obtain ⟨p, hp, _⟩ := listed
  rw [remainingFiveFrontierProfiles_eq_nil] at hp
  exact (List.not_mem_nil hp).elim

end Jones.FourteenCrossing
