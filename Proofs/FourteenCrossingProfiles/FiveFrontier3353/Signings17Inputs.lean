import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings17Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 3, 2, 2, 1, 3, 2, 2, 1]

theorem order_eq : kept[17]! = order := by decide +kernel

def codes : List Nat :=
  [9224385575329, 9538148341729, 9538196171338, 11762329959568, 11762377198768, 11762717380057,
   11762764619257, 11765863983088, 11766251402848, 12076140548368, 12079626749488, 12079627333498,
   12079674572698, 12080014169248, 12080014753987, 12080061993187]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings17Inputs
