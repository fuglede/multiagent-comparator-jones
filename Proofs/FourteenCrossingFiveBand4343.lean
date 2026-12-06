import Proofs.FourteenCrossingFiveBand4343A
import Proofs.FourteenCrossingFiveBand4343B
import Proofs.FourteenCrossingFiveBand4343C
import Proofs.FourteenCrossingFiveBand4343D
import Proofs.FourteenCrossingFiveBand4343E
import Proofs.FourteenCrossingFiveBand4343F
import Proofs.FourteenCrossingFiveBand4343G
import Proofs.FourteenCrossingFiveBand4343H
import Proofs.FourteenCrossingFiveBand4343I
import Proofs.FourteenCrossingFiveBand4343J
import Proofs.FourteenCrossingFiveBand4343K
import Proofs.FourteenCrossingFiveBand4343L

namespace Jones.FourteenCrossing.FiveBandCases

def cases4343 : List Case :=
  cases4343A ++ cases4343B ++ cases4343C ++ cases4343D ++
    cases4343E ++ cases4343F ++ cases4343G ++ cases4343H ++
    cases4343I ++ cases4343J ++ cases4343K ++ cases4343L

theorem cases4343_checked : cases4343.all Case.check = true := by
  simp only [cases4343, List.all_append,
    cases4343A_checked, cases4343B_checked, cases4343C_checked, cases4343D_checked,
    cases4343E_checked, cases4343F_checked, cases4343G_checked, cases4343H_checked,
    cases4343I_checked, cases4343J_checked, cases4343K_checked, cases4343L_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
