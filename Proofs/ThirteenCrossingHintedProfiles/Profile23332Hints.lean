import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints23332 (r : List Nat) : List LoweringHint :=
  (rows23332.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows23332_hints_checked :
    rows23332.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints23332_checked (r : List Nat) :
    (hints23332 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows23332 rows23332_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
