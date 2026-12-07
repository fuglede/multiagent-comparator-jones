import Proofs.TwelveCrossingPacked3432.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock0 :
    (ordersForTraceBlock profile3432 [first0] seconds thirds).filter (reversalMinimum 4) = [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3432
