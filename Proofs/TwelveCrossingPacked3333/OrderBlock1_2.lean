import Proofs.TwelveCrossingPacked3333.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3333

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock0_1 :
    (ordersForTraceBlock profile3333 [first0] seconds1 thirds).filter (reversalMinimum 4) =
      [[0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3333
