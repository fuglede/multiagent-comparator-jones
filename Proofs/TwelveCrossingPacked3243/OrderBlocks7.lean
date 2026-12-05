import Proofs.TwelveCrossingPacked3243.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3243

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock2_0 :
    (ordersForTraceBlock profile3243 [first2] seconds0 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3243
