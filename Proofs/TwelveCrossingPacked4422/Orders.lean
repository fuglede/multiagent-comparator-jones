import Proofs.TwelveCrossingPacked4422.OrderBlock1
import Proofs.TwelveCrossingPacked4422.OrderBlock2
import Proofs.TwelveCrossingPacked4422.OrderBlock3
import Proofs.TwelveCrossingPacked4422.OrderBlock4
import Proofs.TwelveCrossingPacked4422.OrderBlock5
import Proofs.TwelveCrossingPacked4422.OrderBlock6
import Proofs.TwelveCrossingPacked4422.OrderBlock7
import Proofs.TwelveCrossingPacked4422.OrderBlock8
import Proofs.TwelveCrossingPacked4422.OrderBlock9
import Proofs.TwelveCrossingPacked4422.OrderBlock10
import Proofs.TwelveCrossingPacked4422.OrderBlock11
import Proofs.TwelveCrossingPacked4422.OrderBlock12
import Proofs.TwelveCrossingPacked4422.OrderBlock13
import Proofs.TwelveCrossingPacked4422.OrderBlock14
import Proofs.TwelveCrossingPacked4422.OrderBlock15
import Proofs.TwelveCrossingPacked4422.OrderBlock16
import Proofs.TwelveCrossingPacked4422.OrderBlock17
import Proofs.TwelveCrossingPacked4422.OrderBlock18_1
import Proofs.TwelveCrossingPacked4422.OrderBlock19_1
import Proofs.TwelveCrossingPacked4422.OrderBlock20
import Proofs.TwelveCrossingPacked4422.OrderBlock21
import Proofs.TwelveCrossingPacked4422.OrderBlock22_1
import Proofs.TwelveCrossingPacked4422.OrderBlock23
import Proofs.TwelveCrossingPacked4422.OrderBlock24
import Proofs.TwelveCrossingPacked4422.OrderBlock25
import Proofs.TwelveCrossingPacked4422.OrderBlock26
import Proofs.TwelveCrossingPacked4422.OrderBlock27_1
import Proofs.TwelveCrossingPacked4422.OrderBlock28
import Proofs.TwelveCrossingPacked4422.OrderBlock29
import Proofs.TwelveCrossingPacked4422.OrderBlock30
import Proofs.TwelveCrossingPacked4422.OrderBlock31_1

namespace Jones.TwelveCrossing.PackedProfiles.P4422

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile4422 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile4422 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile4422 = thirds := by
  decide +kernel

theorem orders4422 : (ordersFor profile4422).filter (reversalMinimum 4) = entries4422.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile4422 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  simp only [ordersForTraceBlock_append_first, List.filter_append]
  try simp only [ordersBlock0, ordersBlock1, ordersBlock2, ordersBlock3, ordersBlock4, ordersBlock5, ordersBlock6, ordersBlock7, ordersBlock8, ordersBlock9, ordersBlock10, ordersBlock11, ordersBlock12, ordersBlock13, ordersBlock14, ordersBlock15, ordersBlock16, ordersBlock19, ordersBlock20, ordersBlock22, ordersBlock23, ordersBlock24, ordersBlock25, ordersBlock27, ordersBlock28, ordersBlock29, List.nil_append, List.append_nil]
  unfold seconds
  simp only [ordersBlock17_0, ordersBlock18_0, ordersBlock21_0, ordersBlock26_0, ordersBlock30_0]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P4422
