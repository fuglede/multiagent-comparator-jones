import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings78Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 3, 2, 1, 2, 1, 3, 2, 1]

theorem order_eq : kept[78]! = order := by decide +kernel

def codes : List Nat :=
  [9270010907029, 9270010907110, 9270360063118, 9273497690782, 9273846840958, 9556276377439,
   9587657436967, 9587657437777, 11811876728878, 11811876734629, 11811876735439, 11815712676577,
   11843257204558, 11843257788406, 11843257794967, 11843606361214, 11846743988878, 11847093145696,
   11847093729625, 12094305681430, 12094306265359, 12098142206497, 12125686734478, 12125687331448,
   12129522675535, 12129522675616, 12129522682177, 12129523265296]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨7, 0, 0, 0, 7⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings78Inputs
