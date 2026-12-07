import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile22432Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints22432 (r : List Nat) : List LoweringHint :=
  (rows22432.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows22432_hints_checked :
    rows22432.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints22432_checked (r : List Nat) :
    (hints22432 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows22432 rows22432_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
