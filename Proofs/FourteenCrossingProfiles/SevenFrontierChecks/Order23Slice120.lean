import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order23Tape

namespace Jones.FourteenCrossing.SevenFrontier.Order23

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice120 : checkSevenPackedSlice order declared (120, 120) = true :=
  checkSlice_of_tape (120, 120) (by decide +kernel)

end Jones.FourteenCrossing.SevenFrontier.Order23
