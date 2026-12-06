import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings379Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 2, 1, 3, 2, 1, 1]

theorem order_eq : kept[379]! = order := by decide +kernel

def codes : List Nat :=
  [8690892734035, 8690892734116, 8690892739867, 8690892740677, 11479893986665, 11479893986746,
   11479894044985, 11479894045795, 11479932781129, 11480281406425, 11480281458913, 11480320195057,
   11480320260667, 11480320261477, 11483380770337, 11483380771147, 11483380830196, 11483768184265,
   11483806986019, 11483806986829, 11511275098033, 11511275098843, 11511313900597, 11511701254666,
   11511701313715, 11511701314525, 11514761823385, 11514761824195, 11514761889805, 11514800625949,
   11514800678437, 11515149303733, 11515188039067, 11515188039877, 11515188098116]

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

end Jones.FourteenCrossing.FiveFrontier3542.Signings379Inputs
