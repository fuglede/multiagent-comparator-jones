import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile382Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints382 (r : List Nat) : List LoweringHint :=
  (rows382.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows382_hints_checked :
    rows382.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints382_checked (r : List Nat) :
    (hints382 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows382 rows382_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
