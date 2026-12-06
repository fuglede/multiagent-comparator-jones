import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile33322Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints33322 (r : List Nat) : List LoweringHint :=
  (rows33322.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows33322_hints_checked :
    rows33322.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints33322_checked (r : List Nat) :
    (hints33322 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows33322 rows33322_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
