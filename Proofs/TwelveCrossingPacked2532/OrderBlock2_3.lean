import Proofs.TwelveCrossingPacked2532.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2532

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock1_2 :
    (ordersForTraceBlock profile2532 [first1] seconds2 thirds).filter (reversalMinimum 4) =
      [[0, 1, 1, 2, 1, 0, 1, 3, 2, 1, 2, 3], [0, 1, 1, 1, 0, 2, 1, 3, 2, 1, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2532
