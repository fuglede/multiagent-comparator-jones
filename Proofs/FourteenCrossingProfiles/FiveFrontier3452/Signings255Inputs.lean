import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings255Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 2, 3, 2, 1, 1, 2]

theorem order_eq : kept[255]! = order := by decide +kernel

def codes : List Nat :=
  [13674631115980, 13674669852124, 13675018477420, 13675018536388, 13984954868620, 13988441646460,
   13988441653021, 13988441705428, 13988441705509, 13988829066868, 13988829066949, 13988829125998,
   16213048955020, 16213048955101, 16213436316460, 16213436316541, 16526820748708, 16526859550462,
   16527208110148, 16527246911902, 16530307533028, 16530346329031, 16530694894468, 16530733690471]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨6, 0, 0, 0, 8⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings255Inputs
