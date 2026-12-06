import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile553Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints553 (r : List Nat) : List LoweringHint :=
  (rows553.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows553_hints_checked :
    rows553.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints553_checked (r : List Nat) :
    (hints553 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows553 rows553_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
