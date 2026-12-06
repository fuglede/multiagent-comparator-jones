import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile562Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints562 (r : List Nat) : List LoweringHint :=
  (rows562.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows562_hints_checked :
    rows562.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints562_checked (r : List Nat) :
    (hints562 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows562 rows562_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
