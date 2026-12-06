import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes0
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes30
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes60
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes90
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes120
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes150
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes180
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes210
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes240
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes270
import Proofs.FourteenCrossingProfiles.SevenCyclicRoutes300

/-! The seven-strand orders excluded by checked cyclic lowerings. -/

namespace Jones.FourteenCrossing.SevenCyclic

open AdjacentProjection

def routes : CyclicLoweringRoutes :=
  routes0 ++ routes30 ++ routes60 ++ routes90 ++ routes120 ++ routes150 ++ routes180 ++ routes210 ++ routes240 ++ routes270 ++ routes300

theorem routes_checked : checkCyclicLoweringRoutes 6 routes = true := by
  simp only [routes, checkCyclicLoweringRoutes_append,
    routes0_checked, routes30_checked, routes60_checked, routes90_checked, routes120_checked, routes150_checked, routes180_checked, routes210_checked, routes240_checked, routes270_checked, routes300_checked]
  rfl

def exclusions : List (List Nat) := routes.map Prod.fst

theorem not_least_of_exclusion (w : BraidWord 6) (listed : unsigned w ∈ exclusions) :
    ¬ IsLeastNormal w :=
  not_least_of_cyclicLoweringRoute w routes_checked listed

end Jones.FourteenCrossing.SevenCyclic
