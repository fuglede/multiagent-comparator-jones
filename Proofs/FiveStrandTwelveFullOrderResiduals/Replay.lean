import Proofs.FourStrandElevenDetection

/-! Explicit reductions for the hardest words in the diagnostic twelve-crossing cover. -/
namespace Jones.FiveStrandTwelve.FullOrder

def wordFromLetters (letters : List Int) : BraidWord 4 :=
  letters.map fun x => ⟨Fin.ofNat 4 (x.natAbs-1), if x > 0 then .positive else .negative⟩

abbrev LongReplay := List Int × List BraidMarkovReplay.Edit

def replayTarget (b : Braid) : Bool := b.word.length ≤ 11 || b.gaps ≤ 2

def acceptsLong (p : LongReplay) : Bool :=
  BraidMarkovReplay.checkTo ⟨4,wordFromLetters p.1⟩ replayTarget p.2

end Jones.FiveStrandTwelve.FullOrder
