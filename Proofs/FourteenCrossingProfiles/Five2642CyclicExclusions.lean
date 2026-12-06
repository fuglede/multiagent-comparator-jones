import Proofs.FourteenCrossingProfiles.Five2642CyclicRoutes0
import Proofs.FourteenCrossingProfiles.Five2642CyclicRoutes78

/-! Checked cyclic lowerings for the `[2,6,4,2]` profile. -/

namespace Jones.FourteenCrossing.Five2642

open AdjacentProjection

def cyclicRoutes : CyclicLoweringRoutes := cyclicRoutes0 ++ cyclicRoutes78

theorem cyclicRoutes_checked : checkCyclicLoweringRoutes 4 cyclicRoutes = true := by
  simp only [cyclicRoutes, checkCyclicLoweringRoutes_append, cyclicRoutes0_checked, cyclicRoutes78_checked]
  rfl

def exclusions : List (List Nat) := cyclicRoutes.map Prod.fst

end Jones.FourteenCrossing.Five2642
