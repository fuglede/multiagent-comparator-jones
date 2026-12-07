import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile364Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints364 (r : List Nat) : List LoweringHint :=
  (rows364.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows364_hints_checked :
    rows364.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints364_checked (r : List Nat) :
    (hints364 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows364 rows364_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
