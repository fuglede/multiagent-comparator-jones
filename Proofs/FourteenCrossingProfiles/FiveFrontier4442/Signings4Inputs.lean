import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings4Inputs

open ThirteenCrossing

def order : List Nat := [0, 1, 0, 1, 0, 2, 1, 0, 3, 2, 1, 2, 3, 2]

theorem order_eq : kept[4]! = order := by decide +kernel

def codes : List Nat :=
  [14859477087400, 14859481338928, 14887715737033, 14887720460953, 14887758776536, 14887758783754,
   14887763035282, 15141863577160, 15141867828688, 15170145266296, 15170145273514, 15170149525042,
   15170188320235, 17401304113975, 17401304645416, 17401342856680, 17401347108208, 17401347160696,
   17401347692137, 17429624545816, 17429624553034, 17429628804562, 17429629394395, 17683729346440,
   17683733597968, 17683733650456, 17683734181897, 17683776697177, 17683777169569, 17683777228618,
   17712011035576, 17712011042794, 17712015294322, 17712015884155]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 478 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings4Inputs
