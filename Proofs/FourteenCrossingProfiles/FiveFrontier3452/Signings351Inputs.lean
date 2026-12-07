import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings351Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 2, 3, 2, 1, 2, 3, 2]

theorem order_eq : kept[351]! = order := by decide +kernel

def codes : List Nat :=
  [14859457856524, 14859496126108, 14859500903164, 14859500903245, 14859500908996, 14887782605503,
   15141882615868, 15141887392924, 15141887393005, 15141887398756, 15141930439726, 15170169095263,
   17401318901884, 17401323684853, 17401366141084, 17429604790060, 17429643060292, 17429643060373,
   17429643650134, 17683752630844, 17683795677484, 17712029550052, 17712029550133, 17712030139894]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨9, 0, 0, 0, 5⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings351Inputs
