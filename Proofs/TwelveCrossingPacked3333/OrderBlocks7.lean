import Proofs.TwelveCrossingPacked3333.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3333

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock4_0 :
    (ordersForTraceBlock profile3333 [first4] seconds0 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

theorem ordersBlock4_1 :
    (ordersForTraceBlock profile3333 [first4] seconds1 thirds).filter AdjacentProjection.reversalMinimumFour = [
    [0, 0, 1, 2, 3, 2, 1, 0, 1, 3, 3, 2],
    [0, 0, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3],
    [0, 0, 1, 3, 2, 2, 1, 0, 1, 3, 2, 3],
    [0, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 3]
  ] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3333
