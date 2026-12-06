import Proofs.FourteenCrossingProfiles.Five3263LastTraces
import Proofs.FourteenCrossingProfiles.Five3263OrderInputs

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stem17Trace30 : ordersFromLastTraceTable 4 ((lastTraces.drop 30).take 15) [[0, 0, 2, 1, 0, 2, 1, 2, 2, 2, 2]] =
    (orders.drop 166).take 5 := by decide +kernel

end Jones.FourteenCrossing.Five3263
