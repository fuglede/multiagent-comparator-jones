import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings111Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 2, 1, 0, 3, 2, 1, 2, 2, 1, 3, 2]

theorem order_eq : kept[111]! = order := by decide +kernel

def codes : List Nat :=
  [14803886011483, 14803886012212, 14835267012043, 14835267071821, 14835267537004, 14835267595972,
   14835267596701, 14835267596782, 14835267602533, 15113861198686, 15117696542044, 15117696601012,
   15117696601741, 15117696601822, 15117696607573, 17345751833251, 17377132833811, 17377132900150,
   17377133424301, 17377133424382, 17377133425030, 17655727019725, 17655727020454, 17659562429341,
   17659562429422, 17659562430070]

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

end Jones.FourteenCrossing.FiveFrontier3452.Signings111Inputs
