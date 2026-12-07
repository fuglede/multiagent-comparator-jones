import Proofs.TwelveCrossingPacked2442.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2442

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ordersBlock0_5 :
    (ordersForTraceBlock profile2442 [first0] seconds5 thirds).filter (reversalMinimum 4) =
      [[0, 1, 1, 2, 1, 0, 3, 2, 1, 2, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2442
