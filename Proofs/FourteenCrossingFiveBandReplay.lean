import Proofs.BandMarkovReplay
import Proofs.FourteenCrossingProfileBatches

/-! A band replay certificate for a five-strand signing. -/

namespace Jones.FourteenCrossing.FiveBandCases

structure Case where
  source : BraidWord 4
  conjugator : BraidWord 4
  seed : BandMarkovReplay.Word
  edits : List BandMarkovReplay.Edit

def Case.check (recipe : Case) : Bool :=
  BandMarkovReplay.checkFrom recipe.source recipe.conjugator recipe.seed shorteningTarget recipe.edits

end Jones.FourteenCrossing.FiveBandCases
