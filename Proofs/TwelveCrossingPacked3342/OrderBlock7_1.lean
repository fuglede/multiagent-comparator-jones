import Proofs.TwelveCrossingPacked3342.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock6_0 :
    (ordersForTraceBlock profile3342 [first6] seconds0 thirds).filter (reversalMinimum 4) =
      [[0, 0, 1, 0, 3, 2, 3, 2, 2, 1, 2, 1], [0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 2, 1], [0, 0, 1, 0, 3, 2, 2, 2, 1, 3, 2, 1], [0, 0, 1, 0, 2, 2, 3, 2, 1, 3, 2, 1], [0, 0, 1, 0, 2, 3, 2, 2, 1, 2, 1, 3], [0, 0, 1, 0, 2, 2, 2, 1, 3, 2, 1, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
