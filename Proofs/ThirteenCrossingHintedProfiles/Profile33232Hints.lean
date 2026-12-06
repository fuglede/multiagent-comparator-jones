import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile33232Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints33232 (r : List Nat) : List LoweringHint :=
  (rows33232.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows33232_hints_checked :
    rows33232.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints33232_checked (r : List Nat) :
    (hints33232 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows33232 rows33232_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
