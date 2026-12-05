import Proofs.TwelveCrossingPacked3243.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3243

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock0_1 :
    (ordersForTraceBlock profile3243 [first0] seconds1 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3243
