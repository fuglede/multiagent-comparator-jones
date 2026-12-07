import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings228Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 2, 3, 2, 2, 1]

theorem order_eq : kept[228]! = order := by decide +kernel

def codes : List Nat :=
  [9221544314515, 9221544314596, 9221544845956, 9221544846037, 9225031098916, 9225031098997,
   9225031630357, 9225031630438, 9535006278100, 9535355441398, 9538492531060, 9538841694358,
   9538842225718, 11763061458580, 11763061517548, 11763410083876, 11763410142115, 11763410142925,
   11763410673556, 11763410674366, 11766547711540, 11766547770508, 11766896926516, 11766896927326,
   11766897452206, 11766897457957, 11766897458767, 12076871516587, 12076871516668, 12076871523229,
   12076872048028, 12076872048109, 12077221263895, 12080358300988, 12080358301069, 12080358832429,
   12080358832510, 12080358891559, 12080707516855]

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

end Jones.FourteenCrossing.FiveFrontier3452.Signings228Inputs
