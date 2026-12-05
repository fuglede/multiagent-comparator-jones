import Proofs.TwelveCrossingPacked5232.OrderBlocks1
import Proofs.TwelveCrossingPacked5232.OrderBlocks2
import Proofs.TwelveCrossingPacked5232.OrderBlocks3
import Proofs.TwelveCrossingPacked5232.OrderBlocks4

namespace Jones.TwelveCrossing.PackedProfiles.P5232

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile5232 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile5232 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile5232 = thirds := by
  decide +kernel

theorem orders5232 : ordersFor profile5232 = entries5232.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile5232 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_first,
    ordersBlock0_0, ordersBlock1_0, ordersBlock2_0, ordersBlock3_0, ordersBlock4_0,
    ordersBlock5_0, ordersBlock6_0, ordersBlock7_0, ordersBlock8_0, ordersBlock9_0,
    List.nil_append, List.append_nil]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P5232
