import Proofs.TwelveCrossingPacked4332.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P4332

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock11_0 :
    (ordersForTraceBlock profile4332 [first11] seconds0 thirds).filter (reversalMinimum 4) =
      [[0, 0, 2, 1, 0, 3, 2, 1, 0, 1, 2, 3], [0, 0, 2, 1, 0, 2, 1, 0, 1, 3, 2, 3], [0, 0, 1, 0, 3, 2, 3, 2, 1, 0, 1, 2], [0, 0, 1, 0, 2, 3, 2, 1, 0, 1, 3, 2], [0, 0, 1, 0, 2, 3, 2, 1, 0, 1, 2, 3], [0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 2, 3], [0, 0, 2, 1, 0, 1, 0, 2, 1, 3, 2, 3], [0, 0, 1, 0, 3, 2, 1, 0, 3, 2, 1, 2], [0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 2], [0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 2, 3], [0, 0, 1, 0, 1, 0, 3, 2, 3, 2, 1, 2], [0, 0, 1, 0, 1, 0, 2, 3, 2, 1, 3, 2], [0, 0, 1, 0, 1, 0, 2, 3, 2, 1, 2, 3], [0, 0, 1, 0, 3, 2, 1, 0, 1, 2, 3, 2], [0, 0, 1, 0, 2, 1, 0, 1, 3, 2, 3, 2], [0, 0, 1, 0, 2, 1, 0, 1, 2, 3, 2, 3], [0, 0, 1, 0, 1, 0, 3, 2, 1, 2, 3, 2], [0, 0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2], [0, 0, 1, 0, 1, 0, 2, 1, 2, 3, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P4332
