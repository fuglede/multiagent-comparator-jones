import Proofs.FourteenCrossingFiveBand4442A
import Proofs.FourteenCrossingFiveBand4442B
import Proofs.FourteenCrossingFiveBand4442C
import Proofs.FourteenCrossingFiveBand4442D
import Proofs.FourteenCrossingFiveBand4442E
import Proofs.FourteenCrossingFiveBand4442F
import Proofs.FourteenCrossingFiveBand4442G
import Proofs.FourteenCrossingFiveBand4442H
import Proofs.FourteenCrossingFiveBand4442I
import Proofs.FourteenCrossingFiveBand4442J
import Proofs.FourteenCrossingFiveBand4442K
import Proofs.FourteenCrossingFiveBand4442L
import Proofs.FourteenCrossingFiveBand4442M
import Proofs.FourteenCrossingFiveBand4442N
import Proofs.FourteenCrossingFiveBand4442O
import Proofs.FourteenCrossingFiveBand4442P
import Proofs.FourteenCrossingFiveBand4442Q
import Proofs.FourteenCrossingFiveBand4442R
import Proofs.FourteenCrossingFiveBand4442S
import Proofs.FourteenCrossingFiveBand4442T
import Proofs.FourteenCrossingFiveBand4442U
import Proofs.FourteenCrossingFiveBand4442V
import Proofs.FourteenCrossingFiveBand4442W
import Proofs.FourteenCrossingFiveBand4442X
import Proofs.FourteenCrossingFiveBand4442Y

namespace Jones.FourteenCrossing.FiveBandCases

def cases4442 : List Case :=
  cases4442A ++ cases4442B ++ cases4442C ++ cases4442D ++
  cases4442E ++ cases4442F ++ cases4442G ++ cases4442H ++
  cases4442I ++ cases4442J ++ cases4442K ++ cases4442L ++
  cases4442M ++ cases4442N ++ cases4442O ++ cases4442P ++
  cases4442Q ++ cases4442R ++ cases4442S ++ cases4442T ++
  cases4442U ++ cases4442V ++ cases4442W ++ cases4442X ++
  cases4442Y

theorem cases4442_checked : cases4442.all Case.check = true := by
  simp only [cases4442, List.all_append,
    cases4442A_checked, cases4442B_checked, cases4442C_checked, cases4442D_checked,
    cases4442E_checked, cases4442F_checked, cases4442G_checked, cases4442H_checked,
    cases4442I_checked, cases4442J_checked, cases4442K_checked, cases4442L_checked,
    cases4442M_checked, cases4442N_checked, cases4442O_checked, cases4442P_checked,
    cases4442Q_checked, cases4442R_checked, cases4442S_checked, cases4442T_checked,
    cases4442U_checked, cases4442V_checked, cases4442W_checked, cases4442X_checked,
    cases4442Y_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
