import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order25Tape

namespace Jones.FourteenCrossing.SevenFrontier.Order25

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice0 : checkSevenPackedSlice order declared (0, 62) = true :=
  checkSlice_of_tape (0, 62) (by decide +kernel)

end Jones.FourteenCrossing.SevenFrontier.Order25
