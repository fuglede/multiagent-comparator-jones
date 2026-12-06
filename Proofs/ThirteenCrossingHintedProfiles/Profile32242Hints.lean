import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile32242Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints32242 (r : List Nat) : List LoweringHint :=
  (rows32242.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows32242_hints_checked :
    rows32242.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints32242_checked (r : List Nat) :
    (hints32242 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows32242 rows32242_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
