import Proofs.ThirteenCrossingProfile22522.CheckBatch00
import Proofs.ThirteenCrossingProfile22522.CheckBatch01
import Proofs.ThirteenCrossingProfile22522.CheckBatch02
import Proofs.ThirteenCrossingProfile22522.CheckBatch03
import Proofs.ThirteenCrossingProfile22522.CheckBatch04
import Proofs.ThirteenCrossingProfile22522.CheckBatch05
import Proofs.ThirteenCrossingProfile22522.CheckBatch06
import Proofs.ThirteenCrossingProfile22522.CheckBatch07
import Proofs.ThirteenCrossingProfile22522.CheckBatch08
import Proofs.ThirteenCrossingProfile22522.CheckBatch09
import Proofs.ThirteenCrossingProfile22522.CheckBatch10
import Proofs.ThirteenCrossingProfile22522.CheckBatch11
import Proofs.ThirteenCrossingProfile22522.CheckBatch12
import Proofs.ThirteenCrossingProfile22522.CheckBatch13
import Proofs.ThirteenCrossingProfile22522.CheckBatch14
import Proofs.ThirteenCrossingProfile22522.CheckBatch15
import Proofs.ThirteenCrossingProfile22522.CheckBatch16
import Proofs.ThirteenCrossingProfile22522.CheckBatch17
import Proofs.ThirteenCrossingProfile22522.Replays

/-! Jones unknot detection for the six-strand profile `[2,2,5,2,2]`. -/

namespace Jones.ThirteenCrossing

namespace Profile22522

private theorem seeds_exact :
    [seed00,seed01,seed02,seed03,seed04,seed05,seed06,seed07,seed08,seed09,seed10,seed11,seed12,seed13] =
      maximalRunSeeds [2,2,5,2,2] 3 := by
  decide +kernel

theorem orders_exact : ordersFor 5 [2,2,5,2,2] = batches.flatten := by
  rw [ordersFor_eq_maximalRunSeeds 5 3 _ (by decide) (by decide), ← seeds_exact]
  change ordersFromSeeds 5 3 [2,2,5,2,2]
    ([seed00] ++ [seed01] ++ [seed02] ++ [seed03] ++ [seed04] ++ [seed05] ++ [seed06] ++
      [seed07] ++ [seed08] ++ [seed09] ++ [seed10] ++ [seed11] ++ [seed12] ++ [seed13]) = batches.flatten
  simp only [ordersFromSeeds_append, checkSeed00, checkSeed01, checkSeed02, checkSeed03, checkSeed04,
    checkSeed05, checkSeed06, checkSeed07, checkSeed08, checkSeed09, checkSeed10, checkSeed11,
    checkSeed12, checkSeed13]
  rfl

theorem batches_checked :
    (batches.flatten.all fun r => (signedPackedCandidates6 r []).all knownResidual) = true := by
  simp only [List.all_flatten, batches, List.all_cons, List.all_nil, checkBatch00, checkBatch01,
    checkBatch02, checkBatch03, checkBatch04, checkBatch05, checkBatch06, checkBatch07, checkBatch08,
    checkBatch09, checkBatch10, checkBatch11, checkBatch12, checkBatch13, checkBatch14, checkBatch15,
    checkBatch16, checkBatch17, Bool.and_self]

end Profile22522

theorem cover22522 : OrdersCovered 5 (ordersFor 5 [2,2,5,2,2]) := by
  rw [Profile22522.orders_exact]
  exact ordersCovered_of_sixStrandPackedCheck _ _ Profile22522.batches_checked
    Profile22522.knownResidual_sound

end Jones.ThirteenCrossing
