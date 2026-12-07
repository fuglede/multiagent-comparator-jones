import Proofs.FourteenCrossingFiveBand3353A
import Proofs.FourteenCrossingFiveBand3353B
import Proofs.FourteenCrossingFiveBand3353C
import Proofs.FourteenCrossingFiveBand3353D
import Proofs.FourteenCrossingFiveBand3353E
import Proofs.FourteenCrossingFiveBand3353F
import Proofs.FourteenCrossingFiveBand3353G
import Proofs.FourteenCrossingFiveBand3353H
import Proofs.FourteenCrossingFiveBand3353I
import Proofs.FourteenCrossingFiveBand3353J
import Proofs.FourteenCrossingFiveBand3353K
import Proofs.FourteenCrossingFiveBand3353L
import Proofs.FourteenCrossingFiveBand3353M
import Proofs.FourteenCrossingFiveBand3353N
import Proofs.FourteenCrossingFiveBand3353O
import Proofs.FourteenCrossingFiveBand3353P

namespace Jones.FourteenCrossing.FiveBandCases

def cases3353 : List Case :=
  cases3353A ++ cases3353B ++ cases3353C ++ cases3353D ++
  cases3353E ++ cases3353F ++ cases3353G ++ cases3353H ++
  cases3353I ++ cases3353J ++ cases3353K ++ cases3353L ++
  cases3353M ++ cases3353N ++ cases3353O ++ cases3353P

theorem cases3353_checked : cases3353.all Case.check = true := by
  simp only [cases3353, List.all_append,
    cases3353A_checked, cases3353B_checked, cases3353C_checked, cases3353D_checked,
    cases3353E_checked, cases3353F_checked, cases3353G_checked, cases3353H_checked,
    cases3353I_checked, cases3353J_checked, cases3353K_checked, cases3353L_checked,
    cases3353M_checked, cases3353N_checked, cases3353O_checked, cases3353P_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
