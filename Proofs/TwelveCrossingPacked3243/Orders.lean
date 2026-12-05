import Proofs.TwelveCrossingPacked3243.OrderBlocks1
import Proofs.TwelveCrossingPacked3243.OrderBlocks2
import Proofs.TwelveCrossingPacked3243.OrderBlocks3
import Proofs.TwelveCrossingPacked3243.OrderBlocks4
import Proofs.TwelveCrossingPacked3243.OrderBlocks5
import Proofs.TwelveCrossingPacked3243.OrderBlocks6
import Proofs.TwelveCrossingPacked3243.OrderBlocks7
import Proofs.TwelveCrossingPacked3243.OrderBlocks8
import Proofs.TwelveCrossingPacked3243.OrderBlocks9

namespace Jones.TwelveCrossing.PackedProfiles.P3243

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile3243 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile3243 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile3243 = thirds := by
  decide +kernel

theorem orders3243 : reversalOrdersFor profile3243 = entries3243.map Prod.fst := by
  rw [reversalOrdersFor, ordersFor_eq_traceBlock profile3243 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  rw [ordersForTraceBlock_filter_reversalFour]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_first, ordersForTraceBlock_append_second, List.filter_append, ordersBlock0_0, ordersBlock0_1, ordersBlock0_2, ordersBlock1_0, ordersBlock1_1, ordersBlock1_2, ordersBlock2_0, ordersBlock2_1, ordersBlock2_2, List.nil_append, List.append_nil]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P3243
