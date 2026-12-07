import Proofs.TwelveCrossingPacked2352.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2352

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock0_3 :
    (ordersForTraceBlock profile2352 [first0] seconds3 thirds).filter (reversalMinimum 4) =
      [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2352
