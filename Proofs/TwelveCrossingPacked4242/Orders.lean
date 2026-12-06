import Proofs.TwelveCrossingPacked4242.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4242

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def firsts4242 : List (List Bool) := [[false, true, false, true, false, false], [false, true, false, false, true, false], [false, false, true, false, true, false], [false, true, false, false, false, true], [false, false, true, false, false, true], [false, false, false, true, false, true]]

private theorem firstsChecked4242 :
    initialTraces profile4242 = firsts4242 := by
  decide +kernel

private def seconds4242 : List (List Bool) := [[true, true, true, false, true, false], [true, true, false, true, true, false], [true, false, true, true, true, false], [true, true, false, true, false, true], [true, false, true, true, false, true], [false, true, true, true, false, true], [true, false, true, false, true, true], [false, true, true, false, true, true], [false, true, false, true, true, true]]

private theorem secondsChecked4242 :
    secondTraces profile4242 = seconds4242 := by
  decide +kernel

private def thirds4242 : List (List Bool) := [[true, false, true, false, false, false], [true, false, false, true, false, false], [false, true, false, true, false, false], [true, false, false, false, true, false], [false, true, false, false, true, false], [false, false, true, false, true, false], [false, true, false, false, false, true], [false, false, true, false, false, true], [false, false, false, true, false, true]]

private theorem thirdsChecked4242 :
    thirdTraces profile4242 = thirds4242 := by
  decide +kernel

private theorem traceBlock4242 :
    ordersForTraceBlock profile4242 firsts4242 seconds4242 thirds4242 = entries4242.map Prod.fst := by
  decide +kernel

theorem orders4242 : ordersFor profile4242 = entries4242.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile4242 (by decide +kernel), firstsChecked4242,
    secondsChecked4242, thirdsChecked4242]
  exact traceBlock4242

end Jones.TwelveCrossing.PackedProfiles.P4242
