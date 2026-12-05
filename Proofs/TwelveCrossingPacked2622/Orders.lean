import Proofs.TwelveCrossingPacked2622.OrderBlock1_1
import Proofs.TwelveCrossingPacked2622.OrderBlock2_1
import Proofs.TwelveCrossingPacked2622.OrderBlock3_1
import Proofs.TwelveCrossingPacked2622.OrderBlock4_1
import Proofs.TwelveCrossingPacked2622.OrderBlock5_1

namespace Jones.TwelveCrossing.PackedProfiles.P2622

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile2622 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile2622 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile2622 = thirds := by
  decide +kernel

theorem orders2622 : ordersFor profile2622 = entries2622.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile2622 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_first, ordersBlock0_0, ordersBlock1_0,
    ordersBlock2_0, ordersBlock3_0, ordersBlock4_0, List.nil_append, List.append_nil]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P2622
