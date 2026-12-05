import Proofs.TwelveCrossingPacked5232.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5232

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def firsts5232 : List (List Bool) := [[false, true, false, true, false, false, false], [false, true, false, false, true, false, false], [false, false, true, false, true, false, false], [false, true, false, false, false, true, false], [false, false, true, false, false, true, false], [false, false, false, true, false, true, false], [false, true, false, false, false, false, true], [false, false, true, false, false, false, true], [false, false, false, true, false, false, true], [false, false, false, false, true, false, true]]

private theorem firstsChecked5232 :
    initialTraces profile5232 = firsts5232 := by
  decide +kernel

private def seconds5232 : List (List Bool) := [[true, true, false, true, false], [true, false, true, true, false], [true, false, true, false, true], [false, true, true, false, true], [false, true, false, true, true]]

private theorem secondsChecked5232 :
    secondTraces profile5232 = seconds5232 := by
  decide +kernel

private def thirds5232 : List (List Bool) := [[true, false, true, false, false], [true, false, false, true, false], [false, true, false, true, false], [false, true, false, false, true], [false, false, true, false, true]]

private theorem thirdsChecked5232 :
    thirdTraces profile5232 = thirds5232 := by
  decide +kernel

private theorem traceBlock5232 :
    ordersForTraceBlock profile5232 firsts5232 seconds5232 thirds5232 = entries5232.map Prod.fst := by
  decide +kernel

theorem orders5232 : ordersFor profile5232 = entries5232.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile5232 (by decide +kernel), firstsChecked5232,
    secondsChecked5232, thirdsChecked5232]
  exact traceBlock5232

end Jones.TwelveCrossing.PackedProfiles.P5232
