import Proofs.TwelveCrossingPacked4332.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P4332

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock14 :
    (ordersForTraceBlock profile4332 [first14] seconds thirds).filter (reversalMinimum 4) = [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P4332
