import Proofs.FourteenCrossingFiveBand3542A
import Proofs.FourteenCrossingFiveBand3542B
import Proofs.FourteenCrossingFiveBand3542C
import Proofs.FourteenCrossingFiveBand3542D
import Proofs.FourteenCrossingFiveBand3542E
import Proofs.FourteenCrossingFiveBand3542F
import Proofs.FourteenCrossingFiveBand3542G
import Proofs.FourteenCrossingFiveBand3542H
import Proofs.FourteenCrossingFiveBand3542I
import Proofs.FourteenCrossingFiveBand3542J
import Proofs.FourteenCrossingFiveBand3542K
import Proofs.FourteenCrossingFiveBand3542L
import Proofs.FourteenCrossingFiveBand3542M
import Proofs.FourteenCrossingFiveBand3542N
import Proofs.FourteenCrossingFiveBand3542O
import Proofs.FourteenCrossingFiveBand3542P
import Proofs.FourteenCrossingFiveBand3542Q
import Proofs.FourteenCrossingFiveBand3542R
import Proofs.FourteenCrossingFiveBand3542S
import Proofs.FourteenCrossingFiveBand3542T
import Proofs.FourteenCrossingFiveBand3542U
import Proofs.FourteenCrossingFiveBand3542V
import Proofs.FourteenCrossingFiveBand3542W
import Proofs.FourteenCrossingFiveBand3542X
import Proofs.FourteenCrossingFiveBand3542Y

namespace Jones.FourteenCrossing.FiveBandCases

def cases3542 : List Case :=
  cases3542A ++ cases3542B ++ cases3542C ++ cases3542D ++
  cases3542E ++ cases3542F ++ cases3542G ++ cases3542H ++
  cases3542I ++ cases3542J ++ cases3542K ++ cases3542L ++
  cases3542M ++ cases3542N ++ cases3542O ++ cases3542P ++
  cases3542Q ++ cases3542R ++ cases3542S ++ cases3542T ++
  cases3542U ++ cases3542V ++ cases3542W ++ cases3542X ++
  cases3542Y

theorem cases3542_checked : cases3542.all Case.check = true := by
  simp only [cases3542, List.all_append,
    cases3542A_checked, cases3542B_checked, cases3542C_checked, cases3542D_checked,
    cases3542E_checked, cases3542F_checked, cases3542G_checked, cases3542H_checked,
    cases3542I_checked, cases3542J_checked, cases3542K_checked, cases3542L_checked,
    cases3542M_checked, cases3542N_checked, cases3542O_checked, cases3542P_checked,
    cases3542Q_checked, cases3542R_checked, cases3542S_checked, cases3542T_checked,
    cases3542U_checked, cases3542V_checked, cases3542W_checked, cases3542X_checked,
    cases3542Y_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
