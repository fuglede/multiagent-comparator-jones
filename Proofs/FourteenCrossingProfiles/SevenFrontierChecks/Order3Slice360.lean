import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order3Tape

namespace Jones.FourteenCrossing.SevenFrontier.Order3

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice360 : checkSevenPackedSlice order declared (360, 104) = true :=
  checkSlice_of_tape (360, 104) (by decide +kernel)

end Jones.FourteenCrossing.SevenFrontier.Order3
