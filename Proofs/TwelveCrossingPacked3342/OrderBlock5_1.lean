import Proofs.TwelveCrossingPacked3342.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock4_0 :
    (ordersForTraceBlock profile3342 [first4] seconds0 thirds).filter (reversalMinimum 4) =
      [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3342
