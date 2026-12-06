import Proofs.FourteenCrossingRegisteredCyclicExclusions
import Proofs.FourteenCrossingSevenSymmetricExclusions
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Routes
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Routes

/-! Register both cyclic and symmetric lowering certificates. -/

namespace Jones.FourteenCrossing

open AdjacentProjection

def fiveFrontierOrderExclusions : List (List Nat) :=
  FiveFrontier3254.exclusions ++ FiveFrontier4334.exclusions

def registeredOrderExclusions (n : Nat) : List (List Nat) :=
  registeredCyclicExclusions n ++
    if n = 4 then fiveFrontierOrderExclusions else if n = 6 then SevenSymmetric.exclusions else []

theorem registeredCyclicExclusions_subset (n : Nat) :
    registeredCyclicExclusions n ⊆ registeredOrderExclusions n :=
  fun _ member => List.mem_append_left _ member

theorem fiveFrontierOrderExclusions_subset :
    fiveFrontierOrderExclusions ⊆ registeredOrderExclusions 4 :=
  fun _ member => List.mem_append_right _ member

theorem orderExclusion_contradicts_minimum (w : BraidWord n)
    (listed : unsigned w ∈ registeredOrderExclusions n) (least : IsLeastNormal w)
    (minimum : IsLeastDetectionOrder w) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : False := by
  rcases List.mem_append.mp listed with cyclic | symmetric
  · exact not_least_of_registeredCyclicExclusion w cyclic least
  by_cases width : n = 4
  · subst n
    have listed : unsigned w ∈ fiveFrontierOrderExclusions := by simpa using symmetric
    rcases List.mem_append.mp listed with first | second
    · exact FiveFrontier3254.not_minimum_of_exclusion w first knot unit minimum
    · exact FiveFrontier4334.not_minimum_of_exclusion w second knot unit minimum
  · by_cases seven : n = 6
    · subst n
      exact SevenSymmetric.not_minimum_of_exclusion w (by simpa using symmetric) knot unit minimum
    · simp [width, seven] at symmetric

end Jones.FourteenCrossing
