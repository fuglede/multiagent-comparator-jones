import Proofs.TwelveCrossingPacked3243.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3243

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock0_2 :
    (ordersForTraceBlock profile3243 [first0] seconds2 thirds).filter (reversalMinimum 4) =
      [[0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 2, 2], [0, 0, 1, 0, 3, 3, 2, 1, 2, 3, 2, 2], [0, 0, 1, 0, 3, 2, 1, 3, 2, 3, 2, 2], [0, 0, 1, 0, 3, 2, 1, 2, 3, 3, 2, 2], [0, 0, 1, 0, 3, 3, 2, 1, 2, 2, 3, 2], [0, 0, 1, 0, 3, 2, 1, 3, 2, 2, 3, 2], [0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 3, 2], [0, 0, 1, 0, 3, 2, 1, 2, 2, 3, 3, 2], [0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 3, 2], [0, 0, 1, 0, 3, 2, 1, 3, 2, 2, 2, 3], [0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 2, 3], [0, 0, 1, 0, 3, 2, 1, 2, 3, 2, 2, 3], [0, 0, 1, 0, 2, 1, 3, 2, 3, 2, 2, 3], [0, 0, 1, 0, 2, 1, 2, 3, 3, 2, 2, 3], [0, 0, 1, 0, 3, 2, 1, 2, 2, 3, 2, 3], [0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 3], [0, 0, 1, 0, 2, 1, 2, 2, 3, 3, 2, 3], [0, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3], [0, 0, 1, 0, 2, 1, 2, 3, 2, 2, 3, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3243
