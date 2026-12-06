import Proofs.FourteenCrossingFiveBand2552A
import Proofs.FourteenCrossingFiveBand2552B
import Proofs.FourteenCrossingFiveBand2552C
import Proofs.FourteenCrossingFiveBand2552D
import Proofs.FourteenCrossingFiveBand2552E
import Proofs.FourteenCrossingFiveBand2552F
import Proofs.FourteenCrossingFiveBand2552G
import Proofs.FourteenCrossingFiveBand2552H
import Proofs.FourteenCrossingFiveBand2552I

namespace Jones.FourteenCrossing.FiveBandCases

def cases2552 : List Case :=
  cases2552A ++ cases2552B ++ cases2552C ++ cases2552D ++
  cases2552E ++ cases2552F ++ cases2552G ++ cases2552H ++
  cases2552I

theorem cases2552_checked : cases2552.all Case.check = true := by
  simp only [cases2552, List.all_append,
    cases2552A_checked, cases2552B_checked, cases2552C_checked, cases2552D_checked,
    cases2552E_checked, cases2552F_checked, cases2552G_checked, cases2552H_checked,
    cases2552I_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
