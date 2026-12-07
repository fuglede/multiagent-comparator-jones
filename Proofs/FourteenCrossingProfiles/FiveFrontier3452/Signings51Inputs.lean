import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings51Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 2, 1, 0, 2, 3, 2, 2, 1, 1, 2, 3]

theorem order_eq : kept[51]! = order := by decide +kernel

def codes : List Nat :=
  [19312431043123, 19312431102163, 19312431627691, 19312435885051, 19346869004491, 19346873261851,
   19347298946092, 19594860579604, 19594860638644, 19594865362573, 19594865421613, 19629297956404,
   19629298015444, 19629302739364, 19629302739373, 19629302798413, 19629302798422, 19629728482573,
   21854296930411, 21888734307211, 22136726407933, 22136726466973, 22136731190902, 22136731249942,
   22171163784724, 22171163784733, 22171163843773, 22171163843782, 22171168567702, 22171168626742]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨3, 0, 0, 1, 10⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings51Inputs
