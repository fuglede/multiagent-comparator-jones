import Proofs.TwelveCrossingPacked3333.OrderBlocks1
import Proofs.TwelveCrossingPacked3333.OrderBlocks2
import Proofs.TwelveCrossingPacked3333.OrderBlocks3
import Proofs.TwelveCrossingPacked3333.OrderBlocks4
import Proofs.TwelveCrossingPacked3333.OrderBlocks5
import Proofs.TwelveCrossingPacked3333.OrderBlocks6
import Proofs.TwelveCrossingPacked3333.OrderBlocks7
import Proofs.TwelveCrossingPacked3333.OrderBlocks8
import Proofs.TwelveCrossingPacked3333.OrderBlocks9
import Proofs.TwelveCrossingPacked3333.OrderBlocks10
import Proofs.TwelveCrossingPacked3333.OrderBlocks10Tail
import Proofs.TwelveCrossingPacked3333.OrderBlocks11

namespace Jones.TwelveCrossing.PackedProfiles.P3333

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile3333 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile3333 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile3333 = thirds := by
  decide +kernel

theorem orders3333 : reversalOrdersFor profile3333 = entries3333.map Prod.fst := by
  rw [reversalOrdersFor, ordersFor_eq_traceBlock profile3333 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  rw [ordersForTraceBlock_filter_reversalFour]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_first, ordersForTraceBlock_append_second, List.filter_append, ordersBlock0_0, ordersBlock0_1, ordersBlock0_2, ordersBlock1_0, ordersBlock1_1, ordersBlock1_2, ordersBlock2_0, ordersBlock2_1, ordersBlock2_2, ordersBlock3_0, ordersBlock3_1, ordersBlock3_2, ordersBlock4_0, ordersBlock4_1, ordersBlock4_2, ordersBlock5_0, ordersBlock5_1, ordersBlock5_2, ordersBlock6_0, ordersBlock6_1, ordersBlock6_2, List.nil_append, List.append_nil]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P3333
