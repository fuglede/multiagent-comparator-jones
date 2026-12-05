import Proofs.TwelveCrossingPacked4422.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P4422

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock15 :
    (ordersForTraceBlock profile4422 [first15] seconds thirds).filter (reversalMinimum 4) = [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P4422
