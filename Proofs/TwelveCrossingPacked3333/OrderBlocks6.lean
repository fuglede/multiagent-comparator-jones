import Proofs.TwelveCrossingPacked3333.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3333

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock3_1 :
    (ordersForTraceBlock profile3333 [first3] seconds1 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

theorem ordersBlock3_2 :
    (ordersForTraceBlock profile3333 [first3] seconds2 thirds).filter AdjacentProjection.reversalMinimumFour = [
    [0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 2, 3]
  ] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3333
