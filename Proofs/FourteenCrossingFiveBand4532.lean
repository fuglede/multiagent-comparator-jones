import Proofs.FourteenCrossingFiveBand4532A
import Proofs.FourteenCrossingFiveBand4532B
import Proofs.FourteenCrossingFiveBand4532C
import Proofs.FourteenCrossingFiveBand4532D
import Proofs.FourteenCrossingFiveBand4532E
import Proofs.FourteenCrossingFiveBand4532F
import Proofs.FourteenCrossingFiveBand4532G
import Proofs.FourteenCrossingFiveBand4532H
import Proofs.FourteenCrossingFiveBand4532I
import Proofs.FourteenCrossingFiveBand4532J
import Proofs.FourteenCrossingFiveBand4532K
import Proofs.FourteenCrossingFiveBand4532L
import Proofs.FourteenCrossingFiveBand4532M
import Proofs.FourteenCrossingFiveBand4532N
import Proofs.FourteenCrossingFiveBand4532O

namespace Jones.FourteenCrossing.FiveBandCases

def cases4532 : List Case :=
  cases4532A ++ cases4532B ++ cases4532C ++ cases4532D ++
    cases4532E ++ cases4532F ++ cases4532G ++ cases4532H ++
    cases4532I ++ cases4532J ++ cases4532K ++ cases4532L ++
    cases4532M ++ cases4532N ++ cases4532O

theorem cases4532_checked : cases4532.all Case.check = true := by
  simp only [cases4532, List.all_append,
    cases4532A_checked, cases4532B_checked, cases4532C_checked, cases4532D_checked,
    cases4532E_checked, cases4532F_checked, cases4532G_checked, cases4532H_checked,
    cases4532I_checked, cases4532J_checked, cases4532K_checked, cases4532L_checked,
    cases4532M_checked, cases4532N_checked, cases4532O_checked]
  rfl

end Jones.FourteenCrossing.FiveBandCases
