import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order7Tape

namespace Jones.FourteenCrossing.SevenFrontier.Order7

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice120 : checkSevenPackedSlice order declared (120, 111) = true :=
  checkSlice_of_tape (120, 111) (by decide +kernel)

end Jones.FourteenCrossing.SevenFrontier.Order7
