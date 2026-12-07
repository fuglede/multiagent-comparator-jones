import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order3Tape

namespace Jones.FourteenCrossing.SevenFrontier.Order3

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice240 : checkSevenPackedSlice order declared (240, 120) = true :=
  checkSlice_of_tape (240, 120) (by decide +kernel)

end Jones.FourteenCrossing.SevenFrontier.Order3
