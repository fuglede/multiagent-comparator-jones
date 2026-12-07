import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks0
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks1
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks2
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks3
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks4
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks5
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks6
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks7
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks8
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks9
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks10
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks11
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks12
import Proofs.FourteenCrossingProfiles.FiveFrontier4433.RouteChecks13

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection

def routes : List SymmetricCyclicRoute := routes0 ++ routes1 ++ routes2 ++ routes3 ++ routes4 ++ routes5 ++ routes6 ++ routes7 ++ routes8 ++ routes9 ++ routes10 ++ routes11 ++ routes12 ++ routes13

theorem routes_checked : routes.all (SymmetricCyclicRoute.check 4) = true := by
  simp only [routes, List.all_append, routes0_checked, routes1_checked, routes2_checked, routes3_checked, routes4_checked, routes5_checked, routes6_checked, routes7_checked, routes8_checked, routes9_checked, routes10_checked, routes11_checked, routes12_checked, routes13_checked]
  rfl

def exclusions : List (List Nat) := routes.map SymmetricCyclicRoute.source

theorem not_minimum_of_exclusion (w : BraidWord 4) (listed : unsigned w ∈ exclusions)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    ¬ IsLeastDetectionOrder w :=
  not_minimum_of_symmetricCyclicRoutes w listed routes_checked knot unit

end Jones.FourteenCrossing.FiveFrontier4433
