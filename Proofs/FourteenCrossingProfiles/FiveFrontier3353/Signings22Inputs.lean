import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings22Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 2, 1, 3, 2, 3, 2, 1]

theorem order_eq : kept[22]! = order := by decide +kernel

def codes : List Nat :=
  [9281249820568, 9281249821378, 9563679357859, 9591917941144, 9591917941225, 9591960987217,
   9591961046995, 9591961052746, 11823067288576, 11823072602905, 11823110335216, 11823110335297,
   11823115648897, 11851354239634, 11851397286355, 12105496818496, 12105502139386, 12105539865217,
   12105545185378, 12133783768744, 12133783769554, 12133783828522, 12133826816275, 12133826874514]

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

end Jones.FourteenCrossing.FiveFrontier3353.Signings22Inputs
