import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile24232Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints24232 (r : List Nat) : List LoweringHint :=
  (rows24232.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows24232_hints_checked :
    rows24232.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints24232_checked (r : List Nat) :
    (hints24232 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows24232 rows24232_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
