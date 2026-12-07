import Proofs.TwelveCrossingPacked3243.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3243

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock0_0 :
    (ordersForTraceBlock profile3243 [first0] seconds0 thirds).filter (reversalMinimum 4) =
      [[0, 0, 2, 2, 1, 0, 3, 2, 1, 3, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3243
