import Proofs.FourteenCrossingFiveBand2462A
import Proofs.FourteenCrossingFiveBand2462B
import Proofs.FourteenCrossingFiveBand2462C

/-! Combine the checked band replays for the `[2,4,6,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

def cases2462 : List Case := cases2462A ++ cases2462B ++ cases2462C

theorem cases2462_checked : cases2462.all Case.check = true := by
  simp only [cases2462, List.all_append, cases2462A_checked, cases2462B_checked, cases2462C_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
