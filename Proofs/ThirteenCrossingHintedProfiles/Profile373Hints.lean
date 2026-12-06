import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile373Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints373 (r : List Nat) : List LoweringHint :=
  (rows373.lookup r).getD (loweringHints (decodeIndices 3 r))

private theorem rows373_hints_checked :
    rows373.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 3 r))) = true := by
  decide +kernel

theorem hints373_checked (r : List Nat) :
    (hints373 r).all (checkLoweringHint (decodeIndices 3 r)) = true :=
  lookupHints_checked 3 rows373 rows373_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
