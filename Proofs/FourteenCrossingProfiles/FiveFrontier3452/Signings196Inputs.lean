import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings196Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 3, 2, 1, 2, 1, 3, 2, 1]

theorem order_eq : kept[196]! = order := by decide +kernel

def codes : List Nat :=
  [9273497572684, 9304878100852, 9556275669499, 9556275669580, 9556276200940, 9556276201021,
   9556276265902, 9587656729108, 9587656729189, 9587656794070, 9587657260549, 9587657260630,
   9587657325430, 11811876085819, 11811876085900, 11811876617260, 11811876617341, 11815712558479,
   11843257145428, 11843257145509, 11843257676869, 11843257676950, 11846744461351, 11847093086647,
   11847093552478, 12094305622381, 12094306088212, 12094654713508, 12097792872532, 12098141497099,
   12098141497909, 12098142028540, 12098142029350, 12125686616380, 12129173400700, 12129522556708,
   12129522557518, 12129523088149, 12129523088959]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨7, 0, 0, 0, 7⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings196Inputs
