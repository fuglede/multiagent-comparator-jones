import Proofs.FourteenCrossingProfiles.Five2642StemTable

namespace Jones.FourteenCrossing.Five2642

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem threeStemPart1 : threeStemExtensions [2,6,4,2] [0, 1, 1, 1, 1, 0, 1, 1] =
    (stemTable.drop 200).take 200 := by decide +kernel

end Jones.FourteenCrossing.Five2642
