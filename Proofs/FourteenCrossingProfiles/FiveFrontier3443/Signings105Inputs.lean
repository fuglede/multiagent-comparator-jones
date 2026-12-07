import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings105Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 2, 2, 1, 3]

theorem order_eq : kept[105]! = order := by decide +kernel

def codes : List Nat :=
  [18852473231677, 18852473231758, 18852473290078, 19100375105518, 19100375111998, 19100418093190,
   19100418152158, 19134859780567, 19134902767429, 19134902768239, 19135285937119, 19135285943680,
   21394296071686, 21394296078247, 21394339124968, 21642240940327, 21642240940408, 21642283928080,
   21676725615457, 21676768603129, 21677108725288, 21677151765448]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨6, 0, 0, 1, 8⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings105Inputs
