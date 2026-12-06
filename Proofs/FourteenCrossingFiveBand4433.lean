import Proofs.FourteenCrossingFiveBand4433A
import Proofs.FourteenCrossingFiveBand4433B
import Proofs.FourteenCrossingFiveBand4433C
import Proofs.FourteenCrossingFiveBand4433D
import Proofs.FourteenCrossingFiveBand4433E
import Proofs.FourteenCrossingFiveBand4433F
import Proofs.FourteenCrossingFiveBand4433G
import Proofs.FourteenCrossingFiveBand4433H
import Proofs.FourteenCrossingFiveBand4433I
import Proofs.FourteenCrossingFiveBand4433J
import Proofs.FourteenCrossingFiveBand4433K
import Proofs.FourteenCrossingFiveBand4433L
import Proofs.FourteenCrossingFiveBand4433M
import Proofs.FourteenCrossingFiveBand4433N
import Proofs.FourteenCrossingFiveBand4433O
import Proofs.FourteenCrossingFiveBand4433P
import Proofs.FourteenCrossingFiveBand4433Q
import Proofs.FourteenCrossingFiveBand4433R
import Proofs.FourteenCrossingFiveBand4433S
import Proofs.FourteenCrossingFiveBand4433T
import Proofs.FourteenCrossingFiveBand4433U

namespace Jones.FourteenCrossing.FiveBandCases

def cases4433 : List Case :=
  cases4433A ++ cases4433B ++ cases4433C ++ cases4433D ++
  cases4433E ++ cases4433F ++ cases4433G ++ cases4433H ++
  cases4433I ++ cases4433J ++ cases4433K ++ cases4433L ++
  cases4433M ++ cases4433N ++ cases4433O ++ cases4433P ++
  cases4433Q ++ cases4433R ++ cases4433S ++ cases4433T ++
  cases4433U

theorem cases4433_checked : cases4433.all Case.check = true := by
  simp only [cases4433, List.all_append,
    cases4433A_checked, cases4433B_checked, cases4433C_checked, cases4433D_checked,
    cases4433E_checked, cases4433F_checked, cases4433G_checked, cases4433H_checked,
    cases4433I_checked, cases4433J_checked, cases4433K_checked, cases4433L_checked,
    cases4433M_checked, cases4433N_checked, cases4433O_checked, cases4433P_checked,
    cases4433Q_checked, cases4433R_checked, cases4433S_checked, cases4433T_checked,
    cases4433U_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
