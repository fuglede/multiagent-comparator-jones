import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier2552.Signings10Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 1, 2, 2, 1, 0, 3, 2, 1, 2, 1, 3, 2]

theorem order_eq : kept[10]! = order := by decide +kernel

def codes : List Nat :=
  [14799717453997, 14799717461197, 14834236148560, 14834240399998, 14834240924239, 14834240931439,
   15082142207509, 15082142214709, 15116665153510, 15116665677751, 15116665684951, 15116670519769,
   15116670526969, 17341578499357, 17341578506557, 17341582809934, 17341583341375, 17341583348575,
   17376106811617, 17376106818817, 17624007563446, 17624008094887, 17624008102087, 17624012877766,
   17658531565129, 17658531572329]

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

end Jones.FourteenCrossing.FiveFrontier2552.Signings10Inputs
