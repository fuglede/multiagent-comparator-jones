import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile32422Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints32422 (r : List Nat) : List LoweringHint :=
  (rows32422.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows32422_hints_checked :
    rows32422.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints32422_checked (r : List Nat) :
    (hints32422 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows32422 rows32422_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
