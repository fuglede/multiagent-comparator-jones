import Proofs.ThirteenCrossingHintedProfiles.Table
import Proofs.ThirteenCrossingHintedProfiles.Profile32323Rows

namespace Jones.ThirteenCrossing.HintedProfiles

open AdjacentProjection

def hints32323 (r : List Nat) : List LoweringHint :=
  (rows32323.lookup r).getD (loweringHints (decodeIndices 5 r))

private theorem rows32323_hints_checked :
    rows32323.all (fun (r,hints) => hints.all (checkLoweringHint (decodeIndices 5 r))) = true := by
  decide +kernel

theorem hints32323_checked (r : List Nat) :
    (hints32323 r).all (checkLoweringHint (decodeIndices 5 r)) = true :=
  lookupHints_checked 5 rows32323 rows32323_hints_checked r

end Jones.ThirteenCrossing.HintedProfiles
