import Proofs.TwelveCrossingPacked2352.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2352

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock0_7 :
    (ordersForTraceBlock profile2352 [first0] seconds7 thirds).filter (reversalMinimum 4) =
      [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2352
