import Proofs.TwelveCrossingPacked3423.OrderBlocks1
import Proofs.TwelveCrossingPacked3423.OrderBlocks2
import Proofs.TwelveCrossingPacked3423.OrderBlocks3
import Proofs.TwelveCrossingPacked3423.OrderBlocks4

namespace Jones.TwelveCrossing.PackedProfiles.P3423

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile3423 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile3423 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile3423 = thirds := by
  decide +kernel

theorem orders3423 : ordersFor profile3423 = entries3423.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile3423 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_first,
    ordersBlock0_0, ordersBlock1_0, ordersBlock2_0, ordersBlock3_0, ordersBlock4_0,
    ordersBlock5_0, ordersBlock6_0, ordersBlock7_0, ordersBlock8_0, ordersBlock9_0,
    ordersBlock10_0, ordersBlock11_0, List.nil_append, List.append_nil]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P3423
