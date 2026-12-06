import Proofs.FourteenCrossingProfiles.Five3362CyclicRoutes0
import Proofs.FourteenCrossingProfiles.Five3362CyclicRoutes78
import Proofs.FourteenCrossingProfiles.Five3362CyclicRoutes156
import Proofs.FourteenCrossingProfiles.Five3362CyclicRoutes234
import Proofs.FourteenCrossingProfiles.Five3362CyclicRoutes312
import Proofs.FourteenCrossingProfiles.Five3362CyclicRoutes390

/-! Checked cyclic lowerings for the `[3,3,6,2]` profile. -/

namespace Jones.FourteenCrossing.Five3362

open AdjacentProjection

def cyclicRoutes : CyclicLoweringRoutes := cyclicRoutes0 ++ cyclicRoutes78 ++ cyclicRoutes156 ++ cyclicRoutes234 ++ cyclicRoutes312 ++ cyclicRoutes390

theorem cyclicRoutes_checked : checkCyclicLoweringRoutes 4 cyclicRoutes = true := by
  simp only [cyclicRoutes, checkCyclicLoweringRoutes_append, cyclicRoutes0_checked, cyclicRoutes78_checked, cyclicRoutes156_checked, cyclicRoutes234_checked, cyclicRoutes312_checked, cyclicRoutes390_checked]
  rfl

def exclusions : List (List Nat) := cyclicRoutes.map Prod.fst

end Jones.FourteenCrossing.Five3362
