import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order5Tape

namespace Jones.FourteenCrossing.SevenFrontier.Order5

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice0 : checkSevenPackedSlice order declared (0, 114) = true :=
  checkSlice_of_tape (0, 114) (by decide +kernel)

end Jones.FourteenCrossing.SevenFrontier.Order5
