import Proofs.TwelveCrossingPacked3333.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P3333

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock4_2 :
    (ordersForTraceBlock profile3333 [first4] seconds2 thirds).filter AdjacentProjection.reversalMinimumFour = [
    [0, 0, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2],
    [0, 0, 1, 2, 1, 0, 3, 2, 1, 3, 2, 3],
    [0, 0, 1, 1, 0, 2, 3, 2, 1, 3, 3, 2],
    [0, 0, 1, 1, 0, 3, 2, 3, 2, 1, 2, 3],
    [0, 0, 1, 1, 0, 3, 2, 2, 1, 3, 2, 3],
    [0, 0, 1, 1, 0, 2, 3, 2, 1, 2, 3, 3],
    [0, 0, 1, 3, 2, 1, 0, 1, 3, 2, 2, 3],
    [0, 0, 1, 3, 2, 1, 0, 1, 2, 3, 2, 3],
    [0, 0, 1, 1, 0, 3, 2, 1, 3, 3, 2, 2],
    [0, 0, 1, 1, 0, 3, 3, 2, 1, 2, 3, 2],
    [0, 0, 1, 1, 0, 3, 2, 1, 3, 2, 2, 3],
    [0, 0, 1, 1, 0, 2, 1, 3, 3, 2, 2, 3],
    [0, 0, 1, 1, 0, 3, 2, 1, 2, 3, 2, 3],
    [0, 0, 1, 1, 0, 2, 1, 3, 2, 2, 3, 3]
  ] := by
  decide +kernel

theorem ordersBlock5_0 :
    (ordersForTraceBlock profile3333 [first5] seconds0 thirds).filter AdjacentProjection.reversalMinimumFour = [] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P3333
