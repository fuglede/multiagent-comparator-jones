import Proofs.FourteenCrossingFiveBand3443A
import Proofs.FourteenCrossingFiveBand3443B
import Proofs.FourteenCrossingFiveBand3443C
import Proofs.FourteenCrossingFiveBand3443D
import Proofs.FourteenCrossingFiveBand3443E
import Proofs.FourteenCrossingFiveBand3443F
import Proofs.FourteenCrossingFiveBand3443G
import Proofs.FourteenCrossingFiveBand3443H
import Proofs.FourteenCrossingFiveBand3443I
import Proofs.FourteenCrossingFiveBand3443J
import Proofs.FourteenCrossingFiveBand3443K
import Proofs.FourteenCrossingFiveBand3443L
import Proofs.FourteenCrossingFiveBand3443M
import Proofs.FourteenCrossingFiveBand3443N
import Proofs.FourteenCrossingFiveBand3443O
import Proofs.FourteenCrossingFiveBand3443P
import Proofs.FourteenCrossingFiveBand3443Q
import Proofs.FourteenCrossingFiveBand3443R
import Proofs.FourteenCrossingFiveBand3443S
import Proofs.FourteenCrossingFiveBand3443T
import Proofs.FourteenCrossingFiveBand3443U
import Proofs.FourteenCrossingFiveBand3443V
import Proofs.FourteenCrossingFiveBand3443W
import Proofs.FourteenCrossingFiveBand3443X
import Proofs.FourteenCrossingFiveBand3443Y
import Proofs.FourteenCrossingFiveBand3443Z

namespace Jones.FourteenCrossing.FiveBandCases

def cases3443 : List Case :=
  cases3443A ++ cases3443B ++ cases3443C ++ cases3443D ++
  cases3443E ++ cases3443F ++ cases3443G ++ cases3443H ++
  cases3443I ++ cases3443J ++ cases3443K ++ cases3443L ++
  cases3443M ++ cases3443N ++ cases3443O ++ cases3443P ++
  cases3443Q ++ cases3443R ++ cases3443S ++ cases3443T ++
  cases3443U ++ cases3443V ++ cases3443W ++ cases3443X ++
  cases3443Y ++ cases3443Z

theorem cases3443_checked : cases3443.all Case.check = true := by
  simp only [cases3443, List.all_append,
    cases3443A_checked, cases3443B_checked, cases3443C_checked, cases3443D_checked,
    cases3443E_checked, cases3443F_checked, cases3443G_checked, cases3443H_checked,
    cases3443I_checked, cases3443J_checked, cases3443K_checked, cases3443L_checked,
    cases3443M_checked, cases3443N_checked, cases3443O_checked, cases3443P_checked,
    cases3443Q_checked, cases3443R_checked, cases3443S_checked, cases3443T_checked,
    cases3443U_checked, cases3443V_checked, cases3443W_checked, cases3443X_checked,
    cases3443Y_checked, cases3443Z_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
