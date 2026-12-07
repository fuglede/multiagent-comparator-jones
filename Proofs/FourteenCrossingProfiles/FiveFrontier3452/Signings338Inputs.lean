import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings338Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 2, 1, 3, 2, 2]

theorem order_eq : kept[338]! = order := by decide +kernel

def codes : List Nat :=
  [14357229105412, 14357229111244, 14357577730708, 14388609633580, 14388609639412, 17178037626772,
   17178037685740, 17178037692382, 17178386841748, 17178386842558, 17181524411092, 17181524417734,
   17181873035659, 17181873036469, 17181873567100, 17181873567910, 17181873626878, 17209418154940,
   17209418213908, 17209418220550, 17209767369916, 17209767370726, 17212904939260, 17212904945902,
   17213254095268, 17213254096078, 17213254155046, 17213254626709, 17213254627519]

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

end Jones.FourteenCrossing.FiveFrontier3452.Signings338Inputs
