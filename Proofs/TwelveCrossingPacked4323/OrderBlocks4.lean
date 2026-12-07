import Proofs.TwelveCrossingPacked4323.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P4323

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock12_0 :
    ordersForTraceBlock profile4323 [first12] seconds0 thirds = [[0, 0, 0, 3, 3, 2, 1, 3, 2, 1, 0, 1], [0, 0, 0, 3, 2, 1, 3, 3, 2, 1, 0, 1], [0, 0, 0, 3, 2, 1, 3, 2, 1, 0, 1, 3], [0, 0, 0, 2, 1, 3, 3, 2, 1, 0, 1, 3], [0, 0, 0, 2, 1, 3, 2, 1, 0, 1, 3, 3], [0, 0, 0, 1, 3, 3, 2, 1, 0, 3, 2, 1], [0, 0, 0, 1, 3, 2, 1, 0, 3, 3, 2, 1], [0, 0, 0, 1, 3, 2, 1, 0, 3, 2, 1, 3], [0, 0, 0, 1, 2, 1, 0, 3, 3, 2, 1, 3], [0, 0, 0, 1, 2, 1, 0, 3, 2, 1, 3, 3], [0, 0, 0, 1, 3, 3, 2, 1, 0, 1, 3, 2], [0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 3, 2], [0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 2, 3], [0, 0, 0, 1, 2, 1, 0, 1, 3, 3, 2, 3], [0, 0, 0, 1, 2, 1, 0, 1, 3, 2, 3, 3]] := by
  decide +kernel

theorem ordersBlock13_0 :
    ordersForTraceBlock profile4323 [first13] seconds0 thirds = [] := by
  decide +kernel

theorem ordersBlock14_0 :
    ordersForTraceBlock profile4323 [first14] seconds0 thirds = [] := by
  decide +kernel

theorem ordersBlock15_0 :
    ordersForTraceBlock profile4323 [first15] seconds0 thirds = [[0, 0, 0, 3, 3, 2, 1, 0, 1, 3, 2, 1], [0, 0, 0, 3, 2, 1, 0, 1, 3, 3, 2, 1], [0, 0, 0, 3, 2, 1, 0, 1, 3, 2, 1, 3], [0, 0, 0, 2, 1, 0, 1, 3, 3, 2, 1, 3], [0, 0, 0, 2, 1, 0, 1, 3, 2, 1, 3, 3], [0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 1], [0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 1], [0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 1, 3], [0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 3], [0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 3], [0, 0, 0, 1, 0, 1, 3, 3, 2, 1, 3, 2], [0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 3, 2], [0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 2, 3], [0, 0, 0, 1, 0, 1, 2, 1, 3, 3, 2, 3], [0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P4323
