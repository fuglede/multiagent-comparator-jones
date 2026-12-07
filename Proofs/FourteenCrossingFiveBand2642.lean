import Proofs.FourteenCrossingFiveBand2642A
import Proofs.FourteenCrossingFiveBand2642B

namespace Jones.FourteenCrossing.FiveBandCases

def cases2642 : List Case := cases2642A ++ cases2642B

theorem cases2642_checked : cases2642.all Case.check = true := by
  simp only [cases2642, List.all_append, cases2642A_checked, cases2642B_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
