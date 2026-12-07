import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile34222Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints34222 (r : List Nat) : List LoweringHint :=
  (rows34222.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows34222_hints_checked :
    rows34222.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints34222_checked (r : List Nat) :
    (hints34222 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows34222 rows34222_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
