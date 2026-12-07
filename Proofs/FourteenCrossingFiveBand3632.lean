import Proofs.FourteenCrossingFiveBand3632A
import Proofs.FourteenCrossingFiveBand3632B

/-! Combine checked band replays for the `[3,6,3,2]` signings. -/

namespace Jones.FourteenCrossing.FiveBandCases

def cases3632 : List Case := cases3632A ++ cases3632B

theorem cases3632_checked : cases3632.all Case.check = true := by
  simp only [cases3632, List.all_append, cases3632A_checked, cases3632B_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
