import Proofs.FourStrandSignedTwists
import Proofs.FourStrandUnitConstraints
import Proofs.BraidMarkovReplay

/-!
A short positive seed meets the exact trace pattern suggested by the
normalized exponent-five congruences. A checked Markov replay identifies
its signed full-twist fifth power as the unknot.
-/

namespace Jones.TL₄

/-- The positive seed `(sigma_1 sigma_2)^2 sigma_3`. -/
def fifthPowerExampleSeed : BraidWord 3 :=
  [⟨0,.positive⟩,⟨1,.positive⟩,⟨0,.positive⟩,⟨1,.positive⟩,⟨2,.positive⟩]

/-- The example seed has standard trace `-t^2` and folded trace
`t^3-t^2`. -/
theorem fifthPowerExampleSeed_traces :
    standardTracePolynomial fifthPowerExampleSeed = [(2,-1)] ∧
    foldedTracePolynomial fifthPowerExampleSeed = [(2,-1),(3,1)] := by
  decide +kernel

private def exampleEdits : List BraidMarkovReplay.Edit :=
  [.fixed 3 [.cycle 23, .cancel 0 0, .cycle 24],
  .fixed 3 [.cycle 22, .cancel 0 0, .cycle 23],
  .fixed 3 [.cycle 44, .cancel 0 0, .cycle 2],
  .fixed 3 [.cycle 40, .cancel 0 0, .cycle 1],
  .fixed 3 [.cycle 39, .cancel 0 0],
  .fixed 3 [.cycle 17, .exposeCycle 1, .cycle 38, .cycle 37],
  .fixed 3 [.cycle 3, .cancel 0 0, .cycle 34],
  .fixed 3 [.braid 0 0 0, .cycle 22],
  .fixed 3 [.cycle 17, .cancel 0 0, .cycle 18],
  .fixed 3 [.cycle 16, .cancel 0 0, .cycle 17],
  .fixed 3 [.cycle 13, .braid 0 0 0, .cycle 20],
  .fixed 3 [.cycle 15, .cancel 0 0, .cycle 16],
  .fixed 3 [.cycle 14, .cancel 0 0, .cycle 15],
  .fixed 3 [.cycle 13, .cancel 0 0, .cycle 14],
  .fixed 3 [.cycle 2, .exposeCycle 1, .cycle 26, .cycle 25],
  .fixed 3 [.braid 0 0 0, .cycle 6],
  .fixed 3 [.cycle 20, .cancel 0 0, .cycle 5],
  .fixed 3 [.cycle 18, .exposeCycle 1, .cycle 24, .cycle 7],
  .fixed 3 [.cycle 19, .cancel 0 0, .cycle 4],
  .fixed 3 [.cycle 16, .braid 0 0 0, .cycle 7],
  .fixed 3 [.cycle 18, .cancel 0 0, .cycle 3],
  .fixed 3 [.cycle 17, .cancel 0 0, .cycle 2],
  .fixed 3 [.cycle 16, .cancel 0 0, .cycle 1],
  .fixed 3 [.cycle 6, .braid 0 0 0, .cycle 11],
  .fixed 3 [.cycle 8, .braid 0 0 0, .cycle 9],
  .fixed 3 [.cycle 10, .cancel 0 0, .cycle 5],
  .fixed 3 [.cycle 2, .exposeCycle 1, .cycle 14, .cycle 13],
  .fixed 3 [.cycle 3, .braid 0 0 0, .cycle 12],
  .fixed 3 [.cycle 5, .cancel 0 0, .cycle 8],
  .fixed 3 [.cycle 4, .exposeCycle 1, .cycle 12, .cycle 9],
  .fixed 3 [.cycle 5, .cancel 0 0, .cycle 6],
  .fixed 3 [.cycle 1, .braid 0 0 0, .cycle 10],
  .fixed 3 [.cycle 3, .cancel 0 0, .cycle 6],
  .fixed 3 [.cycle 2, .cancel 0 0, .cycle 5],
  .fixed 3 [.cycle 4, .braid 0 0 0, .cycle 3],
  .trim 5 true,
  .fixed 2 [.cycle 1],
  .fixed 2 [.cycle 4, .cancel 0 0],
  .fixed 2 [.cycle 3, .cancel 0 0],
  .trim 1 true,
  .trim 0 true]

/-- The fifth power of the displayed seed with two negative full twists
has unknot closure. -/
theorem fifthPowerExample_isUnknot :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 fifthPowerExampleSeed).flatten⟩ := by
  apply BraidMarkovReplay.checkUnknot_sound (edits := exampleEdits)
  decide +kernel

end Jones.TL₄
