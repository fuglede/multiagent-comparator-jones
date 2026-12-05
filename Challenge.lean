import Statement

namespace Challenge

open Jones

/-- Every knot whose normalized Jones polynomial is 1 is the unknot. -/
def DetectsUnknot : Prop :=
  ∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient → IsUnknot b

/-- A nontrivial knot whose normalized Jones polynomial is 1. -/
def HasCounterexample : Prop :=
  ∃ b : Braid, IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b

theorem hasCounterexample_iff_not_detectsUnknot : HasCounterexample ↔ ¬ DetectsUnknot := by
  constructor
  · intro ⟨b, knot, polynomial, nontrivial⟩ detects
    exact nontrivial (detects b knot polynomial)
  · intro fails
    apply Classical.byContradiction
    intro noCounterexample
    apply fails
    intro b knot polynomial
    apply Classical.byContradiction
    intro nontrivial
    exact noCounterexample ⟨b, knot, polynomial, nontrivial⟩

/-- Comparator's detection target. For a disproof, use the body of `HasCounterexample`
    as the type of `goal`. -/
theorem goal (b : Braid) (knot : IsKnot b) (polynomial : jonesCoefficient b = oneCoefficient) :
    IsUnknot b := by
  sorry

end Challenge
