import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile42223Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints42223 (r : List Nat) : List LoweringHint :=
  (rows42223.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows42223_hints_checked :
    rows42223.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints42223_checked (r : List Nat) :
    (hints42223 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows42223 rows42223_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
