import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier2552.Signings22Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 1, 2, 1, 0, 3, 2, 1, 2, 1, 3, 2, 2]

theorem order_eq : kept[22]! = order := by decide +kernel

def codes : List Nat :=
  [14353741608805, 14353741667854, 14353742140246, 14353742192005, 14353742199295, 14354090817301,
   14357577601702, 14357578133143, 14357578140433, 14385122668414, 14385122720173, 14385122727463,
   14385123199855, 14385123258904, 14388610043305, 14388958661311, 14388958668601, 14388959192752,
   14388959193481, 14388959199223, 14388959199952, 17178037025374, 17178037026103, 17178037031845,
   17178037032574, 17178037556725, 17178037564015, 17178386182021, 17181872907373, 17181872966422,
   17181873438814, 17181873497863, 17181873505153, 17209418084893, 17209418092183, 17209418623624,
   17212905408025, 17213253966982, 17213254026031, 17213254033321, 17213254498423, 17213254557472]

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

end Jones.FourteenCrossing.FiveFrontier2552.Signings22Inputs
