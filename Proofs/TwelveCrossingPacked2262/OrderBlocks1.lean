import Proofs.TwelveCrossingPacked2262.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2262

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock0_0 :
    ordersForTraceBlock profile2262 [first0] seconds0 thirds = [] := by
  decide +kernel

theorem ordersBlock0_1 :
    ordersForTraceBlock profile2262 [first0] seconds1 thirds = [[0, 1, 0, 3, 2, 2, 2, 3, 2, 2, 1, 2], [0, 1, 0, 2, 3, 2, 2, 2, 3, 2, 1, 2], [0, 1, 0, 2, 2, 3, 2, 2, 2, 1, 3, 2], [0, 1, 0, 2, 3, 2, 2, 2, 2, 1, 2, 3], [0, 1, 0, 2, 2, 2, 3, 2, 2, 1, 2, 3], [0, 1, 0, 2, 2, 2, 2, 2, 1, 3, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2262
