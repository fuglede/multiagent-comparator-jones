import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings4Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 3, 2, 2, 1, 3, 2, 1]

theorem order_eq : kept[4]! = order := by decide +kernel

def codes : List Nat :=
  [9305360708248, 9305360709058, 9556413496507, 9587359778329, 9587790245458, 11812363003954,
   11815849788355, 11843309285776, 11843739752905, 11846796070177, 11847226536577, 12094792533874,
   12094792540354, 12098279318275, 12098279324026, 12125738815696, 12125738822176, 12129225600097,
   12129225605848, 12129656067226]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨5, 0, 0, 0, 9⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings4Inputs
