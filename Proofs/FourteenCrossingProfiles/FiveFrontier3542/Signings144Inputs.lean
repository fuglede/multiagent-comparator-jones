import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings144Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 2, 1, 1, 0, 2, 1, 3, 2, 3, 2, 1]

theorem order_eq : kept[144]! = order := by decide +kernel

def codes : List Nat :=
  [9281242134802, 9281247383602, 9309524361940, 9563672137114, 9591953832082, 9591958614970,
   9591958615051, 9591958615780, 11823065447041, 11851390190269, 12105537965443, 12105542748412,
   12133776613690, 12133776614338, 12133776614419, 12133776679219, 12133781462188, 12133823911858]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨9, 0, 0, 0, 5⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings144Inputs
