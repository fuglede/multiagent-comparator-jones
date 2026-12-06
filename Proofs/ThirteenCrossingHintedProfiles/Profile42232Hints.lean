import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile42232Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints42232 (r : List Nat) : List LoweringHint :=
  (rows42232.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows42232_hints_checked :
    rows42232.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints42232_checked (r : List Nat) :
    (hints42232 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows42232 rows42232_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
