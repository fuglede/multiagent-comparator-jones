import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile33223Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints33223 (r : List Nat) : List LoweringHint :=
  (rows33223.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows33223_hints_checked :
    rows33223.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints33223_checked (r : List Nat) :
    (hints33223 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows33223 rows33223_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
