import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile463Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints463 (r : List Nat) : List LoweringHint :=
  (rows463.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows463_hints_checked :
    rows463.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints463_checked (r : List Nat) :
    (hints463 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows463 rows463_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
