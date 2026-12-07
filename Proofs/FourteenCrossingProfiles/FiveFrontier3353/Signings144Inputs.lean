import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings144Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 2, 1, 3, 2, 2, 3]

theorem order_eq : kept[144]! = order := by decide +kernel

def codes : List Nat :=
  [19388347282864, 19388347282945, 19391834060704, 19391834060785, 19702157813425, 19702157872474,
   19705218387976, 19705257177337, 19705644597745, 19705644597826, 21929786895511, 21929786895592,
   21930174257032, 21930174315352, 21930213045664, 21930213052144, 21930213110464, 21930213111274,
   21933273679264, 21933661034872, 21933699829984, 22243597432552, 22243597432633, 22243984853041,
   22247084210392, 22247084210473, 22247471630881]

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

end Jones.FourteenCrossing.FiveFrontier3353.Signings144Inputs
