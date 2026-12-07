import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints24322 (r : List Nat) : List LoweringHint :=
  (rows24322.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows24322_hints_checked :
    rows24322.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints24322_checked (r : List Nat) :
    (hints24322 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows24322 rows24322_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
