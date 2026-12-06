import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings13Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 1, 0, 1, 2, 3, 2]

theorem order_eq : kept[13]! = order := by decide +kernel

def codes : List Nat :=
  [14854638691729, 14857776325297, 14886014968369, 14886019284850, 14886019816291, 15137067696769,
   15137068293163, 15140205330337, 15168443973409, 15168448821331, 15168449352772, 17396504053570,
   17396504585011, 17399642147065, 17427880861651, 17427885638059, 17678933590051, 17678934121492,
   17682071152105, 17710309866691, 17710310339083, 17710314643099, 17710315115491, 17710315181101]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨1, 0, 0, 0, 8⟩,
  ⟨8, 0, 0, 0, 0⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings13Inputs
