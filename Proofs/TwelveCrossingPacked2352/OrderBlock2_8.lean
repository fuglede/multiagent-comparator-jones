import Proofs.TwelveCrossingPacked2352.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2352

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock1_7 :
    (ordersForTraceBlock profile2352 [first1] seconds7 thirds).filter (reversalMinimum 4) =
      [[0, 1, 0, 2, 1, 3, 2, 1, 2, 3, 2, 2], [0, 1, 0, 2, 1, 3, 2, 1, 2, 2, 2, 3], [0, 1, 0, 2, 1, 2, 1, 3, 2, 2, 2, 3], [0, 1, 0, 1, 2, 3, 2, 1, 3, 2, 2, 2], [0, 1, 0, 1, 2, 3, 2, 1, 2, 3, 2, 2], [0, 1, 0, 1, 2, 3, 2, 1, 2, 2, 3, 2], [0, 1, 0, 1, 2, 3, 2, 1, 2, 2, 2, 3], [0, 1, 0, 1, 3, 2, 1, 2, 3, 2, 2, 2], [0, 1, 0, 1, 3, 2, 1, 2, 2, 2, 3, 2], [0, 1, 0, 1, 2, 1, 3, 2, 2, 2, 3, 2], [0, 1, 0, 1, 2, 1, 2, 3, 2, 2, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2352
