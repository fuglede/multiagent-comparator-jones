import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile23422Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints23422 (r : List Nat) : List LoweringHint :=
  (rows23422.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows23422_hints_checked :
    rows23422.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints23422_checked (r : List Nat) :
    (hints23422 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows23422 rows23422_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
