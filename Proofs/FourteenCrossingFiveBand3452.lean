import Proofs.FourteenCrossingFiveBand3452A
import Proofs.FourteenCrossingFiveBand3452B
import Proofs.FourteenCrossingFiveBand3452C
import Proofs.FourteenCrossingFiveBand3452D
import Proofs.FourteenCrossingFiveBand3452E
import Proofs.FourteenCrossingFiveBand3452F
import Proofs.FourteenCrossingFiveBand3452G
import Proofs.FourteenCrossingFiveBand3452H
import Proofs.FourteenCrossingFiveBand3452I
import Proofs.FourteenCrossingFiveBand3452J
import Proofs.FourteenCrossingFiveBand3452K
import Proofs.FourteenCrossingFiveBand3452L
import Proofs.FourteenCrossingFiveBand3452M
import Proofs.FourteenCrossingFiveBand3452N
import Proofs.FourteenCrossingFiveBand3452O
import Proofs.FourteenCrossingFiveBand3452P
import Proofs.FourteenCrossingFiveBand3452Q
import Proofs.FourteenCrossingFiveBand3452R
import Proofs.FourteenCrossingFiveBand3452S
import Proofs.FourteenCrossingFiveBand3452T
import Proofs.FourteenCrossingFiveBand3452U

namespace Jones.FourteenCrossing.FiveBandCases

def cases3452 : List Case :=
  cases3452A ++ cases3452B ++ cases3452C ++ cases3452D ++
  cases3452E ++ cases3452F ++ cases3452G ++ cases3452H ++
  cases3452I ++ cases3452J ++ cases3452K ++ cases3452L ++
  cases3452M ++ cases3452N ++ cases3452O ++ cases3452P ++
  cases3452Q ++ cases3452R ++ cases3452S ++ cases3452T ++
  cases3452U

theorem cases3452_checked : cases3452.all Case.check = true := by
  simp only [cases3452, List.all_append,
    cases3452A_checked, cases3452B_checked, cases3452C_checked, cases3452D_checked,
    cases3452E_checked, cases3452F_checked, cases3452G_checked, cases3452H_checked,
    cases3452I_checked, cases3452J_checked, cases3452K_checked, cases3452L_checked,
    cases3452M_checked, cases3452N_checked, cases3452O_checked, cases3452P_checked,
    cases3452Q_checked, cases3452R_checked, cases3452S_checked, cases3452T_checked,
    cases3452U_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
