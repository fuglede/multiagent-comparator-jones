import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings148Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 1, 2, 1, 0, 3, 2, 1, 2, 3, 2, 1]

theorem order_eq : kept[148]! = order := by decide +kernel

def codes : List Nat :=
  [9276650496226, 9276650968618, 9308026772866, 9308027245258, 9559075715569, 9559080026146,
   9559080498538, 9590456302786, 9590456775178, 9590461033267, 9590461558147, 11821654482850,
   11821658735188, 11821659259258, 11821659265819, 11853035011828, 11853035535898, 11853035542459,
   11853040325428, 12104084019331, 12104088265108, 12104088795739, 12104088802300, 12135464541748,
   12135465072379, 12135465078940, 12135469861909]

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

end Jones.FourteenCrossing.FiveFrontier3542.Signings148Inputs
