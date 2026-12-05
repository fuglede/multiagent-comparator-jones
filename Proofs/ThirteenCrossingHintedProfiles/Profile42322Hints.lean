import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile42322Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints42322 (r : List Nat) : List LoweringHint :=
  (rows42322.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows42322_hints_checked :
    rows42322.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints42322_checked (r : List Nat) :
    (hints42322 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows42322 rows42322_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
