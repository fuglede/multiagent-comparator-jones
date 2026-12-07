import Proofs.FourteenCrossingFiveBand5432A
import Proofs.FourteenCrossingFiveBand5432B
import Proofs.FourteenCrossingFiveBand5432C
import Proofs.FourteenCrossingFiveBand5432D
import Proofs.FourteenCrossingFiveBand5432E
import Proofs.FourteenCrossingFiveBand5432F
import Proofs.FourteenCrossingFiveBand5432G
import Proofs.FourteenCrossingFiveBand5432H
import Proofs.FourteenCrossingFiveBand5432I
import Proofs.FourteenCrossingFiveBand5432J
import Proofs.FourteenCrossingFiveBand5432K
import Proofs.FourteenCrossingFiveBand5432L

namespace Jones.FourteenCrossing.FiveBandCases

def cases5432 : List Case :=
  cases5432A ++ cases5432B ++ cases5432C ++ cases5432D ++
    cases5432E ++ cases5432F ++ cases5432G ++ cases5432H ++
    cases5432I ++ cases5432J ++ cases5432K ++ cases5432L

theorem cases5432_checked : cases5432.all Case.check = true := by
  simp only [cases5432, List.all_append,
    cases5432A_checked, cases5432B_checked, cases5432C_checked, cases5432D_checked,
    cases5432E_checked, cases5432F_checked, cases5432G_checked, cases5432H_checked,
    cases5432I_checked, cases5432J_checked, cases5432K_checked, cases5432L_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
