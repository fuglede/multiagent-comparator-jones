import Proofs.TwelveCrossingPacked4323.OrderBlocks1
import Proofs.TwelveCrossingPacked4323.OrderBlocks2
import Proofs.TwelveCrossingPacked4323.OrderBlocks3
import Proofs.TwelveCrossingPacked4323.OrderBlocks4

namespace Jones.TwelveCrossing.PackedProfiles.P4323

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile4323 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile4323 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile4323 = thirds := by
  decide +kernel

theorem orders4323 : ordersFor profile4323 = entries4323.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile4323 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_first,
    ordersBlock0_0, ordersBlock1_0, ordersBlock2_0, ordersBlock3_0, ordersBlock4_0,
    ordersBlock5_0, ordersBlock6_0, ordersBlock7_0, ordersBlock8_0, ordersBlock9_0,
    ordersBlock10_0, ordersBlock11_0, ordersBlock12_0, ordersBlock13_0, ordersBlock14_0,
    ordersBlock15_0, List.nil_append, List.append_nil]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P4323
