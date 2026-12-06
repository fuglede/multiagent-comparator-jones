import Proofs.FourteenCrossingRegisteredCyclicExclusions
import Proofs.FourteenCrossingSevenSymmetricExclusions

/-! Register both cyclic and symmetric lowering certificates. -/

namespace Jones.FourteenCrossing

open AdjacentProjection

def registeredOrderExclusions (n : Nat) : List (List Nat) :=
  registeredCyclicExclusions n ++ if n = 6 then SevenSymmetric.exclusions else []

theorem registeredCyclicExclusions_subset (n : Nat) :
    registeredCyclicExclusions n ⊆ registeredOrderExclusions n :=
  fun _ member => List.mem_append_left _ member

theorem orderExclusion_contradicts_minimum (w : BraidWord n)
    (listed : unsigned w ∈ registeredOrderExclusions n) (least : IsLeastNormal w)
    (minimum : IsLeastDetectionOrder w) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : False := by
  rcases List.mem_append.mp listed with cyclic | symmetric
  · exact not_least_of_registeredCyclicExclusion w cyclic least
  by_cases width : n = 6
  · subst n
    exact SevenSymmetric.not_minimum_of_exclusion w (by simpa using symmetric) knot unit minimum
  · simp [width] at symmetric

end Jones.FourteenCrossing
