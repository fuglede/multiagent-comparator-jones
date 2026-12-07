import Proofs.TwelveCrossingPacked3342.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock3_2 :
    (ordersForTraceBlock profile3342 [first3] seconds2 thirds).filter (reversalMinimum 4) =
      [[0, 1, 0, 2, 3, 2, 1, 0, 2, 1, 2, 3], [0, 1, 0, 2, 1, 0, 2, 3, 2, 1, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
