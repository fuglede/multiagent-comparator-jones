import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings89Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 2, 1, 3, 2]

theorem order_eq : kept[89]! = order := by decide +kernel

def codes : List Nat :=
  [14800216776688, 14804048400688, 14804048407249, 14804090974936, 14804090981497, 14831597829736,
   14835429460297, 14835472041106, 15086473160032, 15086477943001, 17373458875096, 17373458881576,
   17377290505657, 17377333079905, 17628338981800, 17659720041409, 17659724824378]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨5, 0, 0, 1, 9⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings89Inputs
