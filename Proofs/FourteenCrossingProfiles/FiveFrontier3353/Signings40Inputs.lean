import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings40Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 1, 3, 2, 2, 3, 3, 2, 1]

theorem order_eq : kept[40]! = order := by decide +kernel

def codes : List Nat :=
  [9566442732961, 9566873134561, 9566873200090, 11826308960578, 11826309492019, 11860741553680,
   11860746337378, 11860746868819, 12108308029768, 12108308560480, 12108733648480, 12108734179921,
   12108738431368, 12108738962080, 12143171025280, 12143171556721]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings40Inputs
