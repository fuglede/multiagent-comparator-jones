import Proofs.TwelveCrossingPacked2442.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2442

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock0_6 :
    (ordersForTraceBlock profile2442 [first0] seconds6 thirds).filter AdjacentProjection.reversalMinimumFour = [[0, 1, 1, 2, 1, 0, 3, 2, 2, 1, 2, 3]] := by
  decide +kernel

theorem ordersBlock0_7 :
    (ordersForTraceBlock profile2442 [first0] seconds7 thirds).filter AdjacentProjection.reversalMinimumFour = [[0, 1, 1, 2, 1, 0, 3, 2, 1, 2, 2, 3], [0, 1, 1, 1, 0, 2, 1, 3, 2, 2, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2442
