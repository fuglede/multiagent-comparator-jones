import Proofs.TwelveCrossingPacked2532.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2532

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock1_0 :
    (ordersForTraceBlock profile2532 [first1] seconds0 thirds).filter (reversalMinimum 4) =
      [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2532
