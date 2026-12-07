import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile32233Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints32233 (r : List Nat) : List LoweringHint :=
  (rows32233.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows32233_hints_checked :
    rows32233.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints32233_checked (r : List Nat) :
    (hints32233 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows32233 rows32233_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
