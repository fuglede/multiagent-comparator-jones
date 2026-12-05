import Proofs.TwelveCrossingPacked2343.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2343

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock1_0 :
    ordersForTraceBlock profile2343 [first1] seconds0 thirds = [] := by
  decide +kernel

theorem ordersBlock1_1 :
    ordersForTraceBlock profile2343 [first1] seconds1 thirds = [] := by
  decide +kernel

theorem ordersBlock1_2 :
    ordersForTraceBlock profile2343 [first1] seconds2 thirds = [[0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 1, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2343
