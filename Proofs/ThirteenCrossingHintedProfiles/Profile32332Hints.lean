import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints32332 (r : List Nat) : List LoweringHint :=
  (rows32332.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows32332_hints_checked :
    rows32332.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints32332_checked (r : List Nat) :
    (hints32332 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows32332 rows32332_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
