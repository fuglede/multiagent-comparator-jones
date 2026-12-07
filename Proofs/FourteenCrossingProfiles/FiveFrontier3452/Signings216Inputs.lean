import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings216Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 1, 3, 2, 1, 2, 3, 2, 1]

theorem order_eq : kept[216]! = order := by decide +kernel

def codes : List Nat :=
  [9276652206460, 9308028483100, 9562224088612, 9562224088693, 9562224153574, 9593600365252,
   9593600365333, 9593600430214, 11818512721108, 11818517503996, 11818517504077, 11821660446151,
   11849893780636, 11849893780717, 11849898563686, 11849899095127, 11853036722791, 11853041440150,
   12100942257589, 12100946974948, 12100947506308, 12104084602612, 12104085134053, 12104089916212,
   12104089917022, 12132323251588, 12132323782948, 12132328034476, 12135466192852, 12135466193662,
   12135470976631]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨8, 0, 0, 0, 6⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings216Inputs
