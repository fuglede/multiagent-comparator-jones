import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile454Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints454 (r : List Nat) : List LoweringHint :=
  (rows454.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows454_hints_checked :
    rows454.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints454_checked (r : List Nat) :
    (hints454 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows454 rows454_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
