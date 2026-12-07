import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings528Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 2, 1, 3, 2, 1, 3, 2]

theorem order_eq : kept[528]! = order := by decide +kernel

def codes : List Nat :=
  [14804267183794, 14804271966763, 14804315006113, 14804315012674, 14835648236842, 14835648242674,
   14835653019811, 15083597355634, 15083602132771, 15083602138603, 15083645179492, 15083645186053,
   15114983198212, 15115026239101, 17346180244762, 17377514064361, 17377514070922, 17377518848140,
   17377556521402, 17377561304371, 17625511007740, 17656844237740, 17656844244301, 17656886693242,
   17656891476211, 17656892066620]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨9, 0, 0, 1, 5⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings528Inputs
