import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks0
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks1
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks2
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks3
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks4
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks5
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks6
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks7
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks8
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks9
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks10
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks11
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks12
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks13
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks14
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks15
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks16
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks17
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks18
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks19
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks20
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks21
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks22
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks23
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks24
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks25
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks26
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks27
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.RouteChecks28

namespace Jones.FourteenCrossing.FiveFrontier3452

open AdjacentProjection

def routes : List SymmetricCyclicRoute := routes0 ++ routes1 ++ routes2 ++ routes3 ++ routes4 ++ routes5 ++ routes6 ++ routes7 ++ routes8 ++ routes9 ++ routes10 ++ routes11 ++ routes12 ++ routes13 ++ routes14 ++ routes15 ++ routes16 ++ routes17 ++ routes18 ++ routes19 ++ routes20 ++ routes21 ++ routes22 ++ routes23 ++ routes24 ++ routes25 ++ routes26 ++ routes27 ++ routes28

theorem routes_checked : routes.all (SymmetricCyclicRoute.check 4) = true := by
  simp only [routes, List.all_append, routes0_checked, routes1_checked, routes2_checked, routes3_checked, routes4_checked, routes5_checked, routes6_checked, routes7_checked, routes8_checked, routes9_checked, routes10_checked, routes11_checked, routes12_checked, routes13_checked, routes14_checked, routes15_checked, routes16_checked, routes17_checked, routes18_checked, routes19_checked, routes20_checked, routes21_checked, routes22_checked, routes23_checked, routes24_checked, routes25_checked, routes26_checked, routes27_checked, routes28_checked]
  rfl

def exclusions : List (List Nat) := routes.map SymmetricCyclicRoute.source

theorem not_minimum_of_exclusion (w : BraidWord 4) (listed : unsigned w ∈ exclusions)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    ¬ IsLeastDetectionOrder w :=
  not_minimum_of_symmetricCyclicRoutes w listed routes_checked knot unit

end Jones.FourteenCrossing.FiveFrontier3452
