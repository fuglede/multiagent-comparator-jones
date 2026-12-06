import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings54Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 1, 3, 2]

theorem order_eq : kept[54]! = order := by decide +kernel

def codes : List Nat :=
  [14799527971345, 14799528029737, 14834047248451, 15081608940922, 15081957507169, 15116476725883,
   17341045173721, 17341045232770, 17341393851505, 17344531485730, 17375912486290, 17375913070219,
   17623474710202, 17623474769251, 17623823328937, 17626960963162, 17626961547091, 17626961553652,
   17658342547651, 17658342607357]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨1, 0, 0, 0, 11⟩,
  ⟨7, 0, 0, 0, 7⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings54Inputs
