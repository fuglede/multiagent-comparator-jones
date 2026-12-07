import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings232Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 1, 0, 2, 3, 2, 1, 2, 1, 3, 2, 1]

theorem order_eq : kept[232]! = order := by decide +kernel

def codes : List Nat :=
  [9270010757665, 9273846698803, 9301391285833, 9305227226971, 9552440235097, 9556276176235,
   9583820763265, 9587656704403, 9587657242405, 11811876054553, 11811876533506, 11811876592555,
   11815712533693, 11843257061674, 11843257120723, 11843257651354, 11847093061861, 12094306069987,
   12094306129036, 12098142011125, 12125686598155, 12125686657204, 12129522539293]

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

end Jones.FourteenCrossing.FiveFrontier3542.Signings232Inputs
