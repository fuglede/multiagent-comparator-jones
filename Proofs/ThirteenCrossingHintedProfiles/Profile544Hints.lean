import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile544Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints544 (r : List Nat) : List LoweringHint :=
  (rows544.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows544_hints_checked :
    rows544.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints544_checked (r : List Nat) :
    (hints544 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows544 rows544_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
