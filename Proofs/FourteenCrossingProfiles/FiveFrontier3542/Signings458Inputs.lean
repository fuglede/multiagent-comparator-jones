import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings458Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 2, 1, 3, 2, 3, 2, 1]

theorem order_eq : kept[458]! = order := by decide +kernel

def codes : List Nat :=
  [9309530211355, 9309530211436, 9309530217916, 9563677461649, 9563677461730, 11823066514378,
   11823109567660, 11823113760139, 11851348209994, 11851348216555, 11851348216636, 11851352409115,
   11851352999524, 11851396038955, 11851396039765, 12105495466849, 12105495466930, 12105539097580,
   12105543289249, 12105543290059, 12133777746556, 12133781939035, 12133824992317]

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

end Jones.FourteenCrossing.FiveFrontier3542.Signings458Inputs
