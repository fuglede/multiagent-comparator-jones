import Proofs.TwelveCrossingPacked2253.OrderBlock1_1
import Proofs.TwelveCrossingPacked2253.OrderBlock1_2
import Proofs.TwelveCrossingPacked2253.OrderBlock1_3
import Proofs.TwelveCrossingPacked2253.OrderBlock1_4
import Proofs.TwelveCrossingPacked2253.OrderBlock1_5

namespace Jones.TwelveCrossing.PackedProfiles.P2253

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile2253 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile2253 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile2253 = thirds := by
  decide +kernel

theorem orders2253 : ordersFor profile2253 = entries2253.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile2253 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_second, ordersBlock0_0, ordersBlock0_1,
    ordersBlock0_2, ordersBlock0_3, ordersBlock0_4, List.nil_append, List.append_nil]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P2253
