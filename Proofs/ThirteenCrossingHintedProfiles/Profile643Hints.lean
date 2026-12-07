import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile643Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints643 (r : List Nat) : List LoweringHint :=
  (rows643.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows643_hints_checked :
    rows643.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints643_checked (r : List Nat) :
    (hints643 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows643 rows643_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
