import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings204Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 1, 2, 3, 3, 2]

theorem order_eq : kept[204]! = order := by decide +kernel

def codes : List Nat :=
  [14925187542286, 14925191793814, 14925191800294, 14925192331006, 14925192331816, 14928248648926,
   14928248649007, 14928673742758, 14928673801807, 14928674273470, 14928674332519, 14928678584776,
   14928679115488, 15238567146286, 15238571922694, 15238571929174, 15238572460696, 15238997606935,
   15242053871638, 15242053930687, 15242058713575, 15242058713656, 15242484338767, 15242484391336,
   15242484397816, 15242489121736, 17467052839174, 17467053311485, 17467053311566, 17467053369886,
   17467057563094, 17467057622143, 17467057627894, 17467058093806, 17467058152855, 17467058160145,
   17470539570358, 17470540160848, 17470544406544, 17470544937256, 17780432968054, 17780437691974,
   17780437751023, 17780437756774, 17780438289025, 17780863376134, 17780863376215, 17780868159103,
   17780868218152, 17783919699238, 17784350159806, 17784350160616, 17784354943504]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 2048 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings204Inputs
