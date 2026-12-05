import Proofs.TwelveCrossingPacked4332.OrderBlock1
import Proofs.TwelveCrossingPacked4332.OrderBlock2
import Proofs.TwelveCrossingPacked4332.OrderBlock3
import Proofs.TwelveCrossingPacked4332.OrderBlock4
import Proofs.TwelveCrossingPacked4332.OrderBlock5
import Proofs.TwelveCrossingPacked4332.OrderBlock6
import Proofs.TwelveCrossingPacked4332.OrderBlock7
import Proofs.TwelveCrossingPacked4332.OrderBlock8
import Proofs.TwelveCrossingPacked4332.OrderBlock9
import Proofs.TwelveCrossingPacked4332.OrderBlock10
import Proofs.TwelveCrossingPacked4332.OrderBlock11
import Proofs.TwelveCrossingPacked4332.OrderBlock12_1
import Proofs.TwelveCrossingPacked4332.OrderBlock13_1
import Proofs.TwelveCrossingPacked4332.OrderBlock14
import Proofs.TwelveCrossingPacked4332.OrderBlock15
import Proofs.TwelveCrossingPacked4332.OrderBlock16_1

namespace Jones.TwelveCrossing.PackedProfiles.P4332

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile4332 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile4332 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile4332 = thirds := by
  decide +kernel

theorem orders4332 : (ordersFor profile4332).filter (reversalMinimum 4) = entries4332.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile4332 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  simp only [ordersForTraceBlock_append_first, List.filter_append]
  try simp only [ordersBlock0, ordersBlock1, ordersBlock2, ordersBlock3, ordersBlock4, ordersBlock5, ordersBlock6, ordersBlock7, ordersBlock8, ordersBlock9, ordersBlock10, ordersBlock13, ordersBlock14, List.nil_append, List.append_nil]
  unfold seconds
  simp only [ordersBlock11_0, ordersBlock12_0, ordersBlock15_0]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P4332
