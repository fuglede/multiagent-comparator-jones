import Proofs.TwelveCrossingPacked2442.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2442

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock0_4 :
    (ordersForTraceBlock profile2442 [first0] seconds4 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

theorem ordersBlock0_5 :
    (ordersForTraceBlock profile2442 [first0] seconds5 thirds).filter AdjacentProjection.reversalMinimumFour = [[0, 1, 2, 1, 3, 2, 1, 0, 2, 1, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2442
