import Proofs.FourteenCrossingFiveBand3533A
import Proofs.FourteenCrossingFiveBand3533B
import Proofs.FourteenCrossingFiveBand3533C
import Proofs.FourteenCrossingFiveBand3533D

namespace Jones.FourteenCrossing.FiveBandCases

def cases3533 : List Case := cases3533A ++ cases3533B ++ cases3533C ++ cases3533D

theorem cases3533_checked : cases3533.all Case.check = true := by
  simp only [cases3533, List.all_append,
    cases3533A_checked, cases3533B_checked, cases3533C_checked, cases3533D_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
