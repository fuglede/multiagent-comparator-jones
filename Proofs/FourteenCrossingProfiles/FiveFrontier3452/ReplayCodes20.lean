import Proofs.FourteenCrossingFiveReplayCodeIndex
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.ReplayInputs

namespace Jones.FourteenCrossing.FiveFrontier3452

def replayCodes20 : List (List Nat × List Nat) := [
  ([0, 0, 1, 0, 1, 2, 1, 3, 2, 1, 2, 3, 2, 2], [14363521471747, 14363526254716, 14394902531356,
    14394907314325]),
  ([0, 0, 1, 0, 1, 2, 1, 2, 1, 3, 2, 3, 2, 2], [17217556806358]),
  ([0, 0, 1, 0, 1, 1, 2, 3, 2, 1, 2, 3, 2, 2], [17187821973820, 17219198250460]),
  ([0, 0, 1, 0, 2, 1, 1, 1, 3, 2, 3, 2, 2, 2], [14305436991316, 17161108042276]),
  ([0, 0, 1, 0, 2, 1, 1, 1, 2, 3, 2, 3, 2, 2], [14365013653180, 14365056706462, 14393338395598,
    17189309017909, 17189346691252]),
  ([0, 0, 1, 0, 2, 1, 1, 1, 3, 2, 2, 2, 3, 2], [15145407658189]),
  ([0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 3, 2, 3, 2], [14901203609956, 14901634077085, 17443069444846,
    17443494532036, 17697604699558]),
  ([0, 0, 1, 0, 2, 1, 1, 1, 2, 3, 2, 2, 2, 3], [21924749655037]),
  ([0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 2, 3, 2, 3], [19726913220940, 19730825099092]),
  ([0, 0, 1, 0, 1, 1, 2, 1, 3, 2, 3, 2, 2, 2], [14308580457541]),
  ([0, 0, 1, 0, 1, 1, 2, 1, 2, 3, 2, 3, 2, 2], [17217591172876])
]

private def indices : List Nat :=
  [1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675,
   1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes20_checked : FiveBandCases.checkCodes paths replayCodes20 = true := by
  apply FiveBandCases.checkCodes_of_code_indices (indices := indices)
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452
