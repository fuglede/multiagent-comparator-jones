import Proofs.TwelveCrossingPacked4422.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P4422

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock26_0 :
    (ordersForTraceBlock profile4422 [first26] seconds0 thirds).filter (reversalMinimum 4) =
      [[0, 0, 1, 0, 3, 2, 1, 0, 3, 2, 1, 1], [0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 1, 3], [0, 0, 1, 0, 3, 2, 1, 0, 1, 3, 2, 1], [0, 0, 1, 0, 2, 1, 0, 1, 3, 2, 1, 3], [0, 0, 1, 0, 1, 0, 3, 2, 1, 3, 2, 1], [0, 0, 1, 0, 1, 0, 2, 1, 3, 2, 1, 3], [0, 0, 1, 0, 3, 2, 1, 0, 1, 1, 3, 2], [0, 0, 1, 0, 2, 1, 0, 1, 1, 3, 2, 3], [0, 0, 1, 0, 1, 0, 3, 2, 1, 1, 3, 2], [0, 0, 1, 0, 1, 0, 2, 1, 1, 3, 2, 3], [0, 0, 1, 0, 1, 0, 1, 3, 2, 1, 3, 2], [0, 0, 1, 0, 1, 0, 1, 2, 1, 3, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P4422
