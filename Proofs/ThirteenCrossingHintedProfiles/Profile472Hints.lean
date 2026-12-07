import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile472Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints472 (r : List Nat) : List LoweringHint :=
  (rows472.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows472_hints_checked :
    rows472.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints472_checked (r : List Nat) :
    (hints472 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows472 rows472_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
