import Proofs.TwelveCrossingPacked5223.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5223

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def firsts5223 : List (List Bool) :=  [
    [false, true, false, true, false, false, false],
    [false, true, false, false, true, false, false],
    [false, false, true, false, true, false, false],
    [false, true, false, false, false, true, false],
    [false, false, true, false, false, true, false],
    [false, false, false, true, false, true, false],
    [false, true, false, false, false, false, true],
    [false, false, true, false, false, false, true],
    [false, false, false, true, false, false, true],
    [false, false, false, false, true, false, true]
  ]

private theorem firstsChecked5223 :
    initialTraces profile5223 = firsts5223 := by
  decide +kernel

private def seconds5223 : List (List Bool) := [[true, false, true, false], [false, true, false, true]]

private theorem secondsChecked5223 :
    secondTraces profile5223 = seconds5223 := by
  decide +kernel

private def thirds5223 : List (List Bool) :=  [
    [true, true, false, true, false],
    [true, false, true, true, false],
    [true, false, true, false, true],
    [false, true, true, false, true],
    [false, true, false, true, true]
  ]

private theorem thirdsChecked5223 :
    thirdTraces profile5223 = thirds5223 := by
  decide +kernel

private theorem traceBlock5223 :
    ordersForTraceBlock profile5223 firsts5223 seconds5223 thirds5223 = entries5223.map Prod.fst := by
  decide +kernel

theorem orders5223 : ordersFor profile5223 = entries5223.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile5223 (by decide +kernel), firstsChecked5223,
    secondsChecked5223, thirdsChecked5223]
  exact traceBlock5223

end Jones.TwelveCrossing.PackedProfiles.P5223
