import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings235Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 3, 2, 2, 3, 2, 2, 3]

theorem order_eq : kept[235]! = order := by decide +kernel

def codes : List Nat :=
  [19389144732319, 19389144733129, 19389144738880, 19389144739690, 19392626734480, 19392631516720,
   19392631517530, 19392631523281, 19392631524091, 19702954745290, 19706006863360, 19706436740080,
   19706441523130, 21930580094248, 22244385906559, 22244385907369, 22244385913120, 22244385913930,
   22244815790650, 22247872690960, 22247872691770, 22247872697521, 22247872698331, 22248302568490]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings235Inputs
