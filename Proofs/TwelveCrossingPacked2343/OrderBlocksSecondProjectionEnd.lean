import Proofs.TwelveCrossingPacked2343.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2343

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock1_3 :
    ordersForTraceBlock profile2343 [first1] seconds3 thirds = [] := by
  decide +kernel

theorem ordersBlock1_4 :
    ordersForTraceBlock profile2343 [first1] seconds4 thirds = [[0, 1, 0, 1, 3, 2, 2, 3, 2, 1, 3, 2], [0, 1, 0, 1, 2, 3, 2, 2, 1, 3, 2, 3], [0, 1, 0, 1, 2, 2, 3, 2, 1, 3, 2, 3]] := by
  decide +kernel

theorem ordersBlock1_5 :
    ordersForTraceBlock profile2343 [first1] seconds5 thirds = [[0, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2], [0, 1, 0, 1, 2, 3, 2, 1, 2, 3, 2, 3], [0, 1, 0, 1, 3, 2, 1, 3, 2, 2, 3, 2], [0, 1, 0, 1, 2, 1, 3, 2, 2, 3, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2343
