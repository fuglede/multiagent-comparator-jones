import Proofs.TwelveCrossingPacked3333.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3333

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock5_1 :
    (ordersForTraceBlock profile3333 [first5] seconds1 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

theorem ordersBlock5_2 :
    (ordersForTraceBlock profile3333 [first5] seconds2 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3333
