import Proofs.TwelveCrossingPacked2532.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2532

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock3_1 :
    (ordersForTraceBlock profile2532 [first3] seconds1 thirds).filter (reversalMinimum 4) =
      [[0, 1, 0, 1, 2, 1, 3, 2, 1, 2, 1, 3], [0, 1, 0, 1, 2, 1, 2, 1, 3, 2, 1, 3], [0, 1, 0, 1, 1, 3, 2, 3, 2, 1, 2, 1], [0, 1, 0, 1, 1, 2, 3, 2, 1, 3, 2, 1], [0, 1, 0, 1, 1, 2, 3, 2, 1, 2, 1, 3], [0, 1, 0, 1, 1, 3, 2, 1, 2, 3, 2, 1], [0, 1, 0, 1, 1, 2, 1, 3, 2, 3, 2, 1], [0, 1, 0, 1, 1, 2, 1, 2, 3, 2, 1, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2532
