import Proofs.TwelveCrossingPacked3432.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock1_1 :
    (ordersForTraceBlock profile3432 [first1] seconds1 thirds).filter (reversalMinimum 4) =
      [[0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 3, 2], [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3], [0, 1, 0, 2, 1, 1, 0, 3, 2, 1, 2, 3], [0, 1, 0, 1, 3, 2, 1, 0, 3, 2, 1, 2], [0, 1, 0, 1, 2, 1, 0, 3, 2, 1, 3, 2], [0, 1, 0, 1, 2, 1, 0, 3, 2, 1, 2, 3], [0, 1, 0, 1, 1, 0, 3, 2, 3, 2, 1, 2], [0, 1, 0, 1, 1, 0, 2, 3, 2, 1, 3, 2], [0, 1, 0, 1, 1, 0, 2, 3, 2, 1, 2, 3], [0, 1, 0, 1, 3, 2, 1, 0, 1, 2, 3, 2], [0, 1, 0, 1, 2, 1, 0, 1, 3, 2, 3, 2], [0, 1, 0, 1, 2, 1, 0, 1, 2, 3, 2, 3], [0, 1, 0, 1, 1, 0, 3, 2, 1, 2, 3, 2], [0, 1, 0, 1, 1, 0, 2, 1, 3, 2, 3, 2], [0, 1, 0, 1, 1, 0, 2, 1, 2, 3, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
