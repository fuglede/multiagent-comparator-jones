import Proofs.TwelveCrossingPacked4323.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P4323

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock8_0 :
    ordersForTraceBlock profile4323 [first8] seconds0 thirds = [] := by
  decide +kernel

theorem ordersBlock9_0 :
    ordersForTraceBlock profile4323 [first9] seconds0 thirds = [] := by
  decide +kernel

theorem ordersBlock10_0 :
    ordersForTraceBlock profile4323 [first10] seconds0 thirds = [] := by
  decide +kernel

theorem ordersBlock11_0 :
    ordersForTraceBlock profile4323 [first11] seconds0 thirds = [[0, 0, 1, 0, 3, 2, 1, 0, 1, 3, 3, 2], [0, 0, 1, 0, 3, 2, 1, 0, 1, 3, 2, 3], [0, 0, 1, 0, 2, 1, 0, 1, 3, 3, 2, 3], [0, 0, 1, 0, 2, 1, 0, 1, 3, 2, 3, 3], [0, 0, 1, 0, 1, 0, 3, 3, 2, 1, 3, 2], [0, 0, 1, 0, 1, 0, 3, 2, 1, 3, 3, 2], [0, 0, 1, 0, 1, 0, 3, 2, 1, 3, 2, 3], [0, 0, 1, 0, 1, 0, 2, 1, 3, 3, 2, 3], [0, 0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P4323
