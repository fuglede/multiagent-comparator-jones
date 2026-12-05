import Proofs.TwelveCrossingPacked2442.OrderBlocks1
import Proofs.TwelveCrossingPacked2442.OrderBlocks2
import Proofs.TwelveCrossingPacked2442.OrderBlocks3
import Proofs.TwelveCrossingPacked2442.OrderBlocks4
import Proofs.TwelveCrossingPacked2442.OrderBlocks5
import Proofs.TwelveCrossingPacked2442.OrderBlocks6
import Proofs.TwelveCrossingPacked2442.OrderBlocks7
import Proofs.TwelveCrossingPacked2442.OrderBlocks8
import Proofs.TwelveCrossingPacked2442.OrderBlocks9
import Proofs.TwelveCrossingPacked2442.OrderBlocks10
import Proofs.TwelveCrossingPacked2442.OrderBlocks11
import Proofs.TwelveCrossingPacked2442.OrderBlocks12
import Proofs.TwelveCrossingPacked2442.OrderBlocks12Tail

namespace Jones.TwelveCrossing.PackedProfiles.P2442

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile2442 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile2442 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile2442 = thirds := by
  decide +kernel

theorem orders2442 : reversalOrdersFor profile2442 = entries2442.map Prod.fst := by
  rw [reversalOrdersFor, ordersFor_eq_traceBlock profile2442 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  rw [ordersForTraceBlock_filter_reversalFour]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_first, ordersForTraceBlock_append_second, List.filter_append, ordersBlock0_0, ordersBlock0_1, ordersBlock0_2, ordersBlock0_3, ordersBlock0_4, ordersBlock0_5, ordersBlock0_6, ordersBlock0_7, ordersBlock1_0, ordersBlock1_1, ordersBlock1_2, ordersBlock1_3, ordersBlock1_4, ordersBlock1_5, ordersBlock1_6, ordersBlock1_7, ordersBlock2_0, ordersBlock2_1, ordersBlock2_2, ordersBlock2_3, ordersBlock2_4, ordersBlock2_5, ordersBlock2_6, ordersBlock2_7, List.nil_append, List.append_nil]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P2442
