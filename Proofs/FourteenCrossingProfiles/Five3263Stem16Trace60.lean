import Proofs.FourteenCrossingProfiles.Five3263LastTraces
import Proofs.FourteenCrossingProfiles.Five3263OrderInputs

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stem16Trace60 : ordersFromLastTraceTable 4 ((lastTraces.drop 60).take 15) [[0, 0, 1, 0, 2, 2, 2, 1, 2, 2, 2]] =
    (orders.drop 151).take 13 := by decide +kernel

end Jones.FourteenCrossing.Five3263
