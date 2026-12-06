import Proofs.TwelveCrossingPacked3333.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3333

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock2_2 :
    (ordersForTraceBlock profile3333 [first2] seconds2 thirds).filter (reversalMinimum 4) =
      [[0, 0, 1, 0, 3, 2, 1, 1, 3, 3, 2, 2], [0, 0, 1, 0, 3, 3, 2, 1, 1, 2, 3, 2], [0, 0, 1, 0, 3, 2, 1, 1, 2, 3, 3, 2], [0, 0, 1, 0, 2, 1, 1, 3, 2, 3, 3, 2], [0, 0, 1, 0, 3, 2, 1, 1, 3, 2, 2, 3], [0, 0, 1, 0, 2, 1, 1, 3, 3, 2, 2, 3], [0, 0, 1, 0, 3, 2, 1, 1, 2, 3, 2, 3], [0, 0, 1, 0, 2, 1, 1, 2, 3, 3, 2, 3], [0, 0, 1, 0, 2, 1, 1, 3, 2, 2, 3, 3], [0, 0, 1, 0, 1, 3, 3, 2, 1, 3, 2, 2], [0, 0, 1, 0, 1, 3, 2, 1, 3, 3, 2, 2], [0, 0, 1, 0, 1, 3, 3, 2, 1, 2, 3, 2], [0, 0, 1, 0, 1, 2, 1, 3, 3, 2, 3, 2], [0, 0, 1, 0, 1, 3, 2, 1, 2, 3, 3, 2], [0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3, 2], [0, 0, 1, 0, 1, 3, 2, 1, 3, 2, 2, 3], [0, 0, 1, 0, 1, 2, 1, 3, 3, 2, 2, 3], [0, 0, 1, 0, 1, 3, 2, 1, 2, 3, 2, 3], [0, 0, 1, 0, 1, 2, 1, 2, 3, 3, 2, 3], [0, 0, 1, 0, 1, 2, 1, 3, 2, 2, 3, 3], [0, 0, 1, 0, 1, 2, 1, 2, 3, 2, 3, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3333
