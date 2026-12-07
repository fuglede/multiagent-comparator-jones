import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile43222Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints43222 (r : List Nat) : List LoweringHint :=
  (rows43222.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows43222_hints_checked :
    rows43222.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints43222_checked (r : List Nat) :
    (hints43222 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows43222 rows43222_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
