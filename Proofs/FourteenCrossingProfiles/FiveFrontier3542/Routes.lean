import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks0
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks1
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks2
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks3
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks4
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks5
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks6
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks7
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks8
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks9
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks10
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks11
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks12
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks13
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks14
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks15
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks16
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks17
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks18
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks19
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks20
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks21
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks22
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks23
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks24
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks25
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks26
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks27
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks28
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks29
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks30
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks31
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks32
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.RouteChecks33

namespace Jones.FourteenCrossing.FiveFrontier3542

open AdjacentProjection

def routes : List SymmetricCyclicRoute := routes0 ++ routes1 ++ routes2 ++ routes3 ++ routes4 ++ routes5 ++ routes6 ++ routes7 ++ routes8 ++ routes9 ++ routes10 ++ routes11 ++ routes12 ++ routes13 ++ routes14 ++ routes15 ++ routes16 ++ routes17 ++ routes18 ++ routes19 ++ routes20 ++ routes21 ++ routes22 ++ routes23 ++ routes24 ++ routes25 ++ routes26 ++ routes27 ++ routes28 ++ routes29 ++ routes30 ++ routes31 ++ routes32 ++ routes33

theorem routes_checked : routes.all (SymmetricCyclicRoute.check 4) = true := by
  simp only [routes, List.all_append, routes0_checked, routes1_checked, routes2_checked, routes3_checked, routes4_checked, routes5_checked, routes6_checked, routes7_checked, routes8_checked, routes9_checked, routes10_checked, routes11_checked, routes12_checked, routes13_checked, routes14_checked, routes15_checked, routes16_checked, routes17_checked, routes18_checked, routes19_checked, routes20_checked, routes21_checked, routes22_checked, routes23_checked, routes24_checked, routes25_checked, routes26_checked, routes27_checked, routes28_checked, routes29_checked, routes30_checked, routes31_checked, routes32_checked, routes33_checked]
  rfl

def exclusions : List (List Nat) := routes.map SymmetricCyclicRoute.source

theorem not_minimum_of_exclusion (w : BraidWord 4) (listed : unsigned w ∈ exclusions)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    ¬ IsLeastDetectionOrder w :=
  not_minimum_of_symmetricCyclicRoutes w listed routes_checked knot unit

end Jones.FourteenCrossing.FiveFrontier3542
