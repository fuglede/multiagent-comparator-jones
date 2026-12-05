import Proofs.FourStrandBurauKernelCheck

/-!
# Bigelow's specialized four-strand Burau kernel word

The example in the repository's copy of "Does the Jones polynomial
detect the unknot?" acts trivially at `t = 2` and `t = 1/2`. At
`t = 3` its first column differs from the identity. The finite
kernel test rejects the word.
-/

namespace Jones.TL₄.BigelowExample

private def a : Crossing 3 := ⟨0, .positive⟩
private def b : Crossing 3 := ⟨1, .positive⟩
private def c : Crossing 3 := ⟨2, .positive⟩

private def flip (x : Crossing 3) : Crossing 3 := ⟨x.index, x.sign.flip⟩

private def psi : BraidWord 3 :=
  [flip a, flip a, flip a, flip b, flip b, flip c, b,
    c, c, c, c, flip b, c, b, a, b, c, c, b, flip a, flip b, flip c, flip c]

/-- Bigelow writes the first factor of the commutator as `(ba)^3`.
The equivalent full twist `(ab)^3` is used here. -/
def word : BraidWord 3 := twistCommutator (ArtinWord.inverseWord psi ++ [b] ++ psi)

private def identityColumn (i : Fin 3) : Vector Rat 3 :=
  Vector.ofFn fun j => if j = i then 1 else 0

theorem word_length : word.length = 106 := rfl

theorem at_two : ∀ i : Fin 3, burauColumnAt 2 word i = identityColumn i := by
  decide +kernel

theorem at_half : ∀ i : Fin 3, burauColumnAt (1 / 2) word i = identityColumn i := by
  decide +kernel

theorem at_three_first_entry : (burauColumnAt 3 word 0).get 0 = -247922164830679 / 43046721 := by
  decide +kernel

theorem rejects_word : checkBurauKernel word = false := by
  decide +kernel

end Jones.TL₄.BigelowExample
