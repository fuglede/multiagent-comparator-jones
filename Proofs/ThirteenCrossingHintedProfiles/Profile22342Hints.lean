import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints22342 (r : List Nat) : List LoweringHint :=
  (rows22342.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows22342_hints_checked :
    rows22342.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints22342_checked (r : List Nat) :
    (hints22342 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows22342 rows22342_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
