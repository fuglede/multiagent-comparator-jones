import Proofs.TwelveCrossingPacked3333.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3333

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock2_2 :
    (ordersForTraceBlock profile3333 [first2] seconds2 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

theorem ordersBlock3_0 :
    (ordersForTraceBlock profile3333 [first3] seconds0 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3333
