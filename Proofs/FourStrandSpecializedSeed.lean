import Proofs.FourStrandTrace
import Proofs.ArtinWord
import Init.Data.Vector.OfFn

/-!
# A simultaneous seed at 2 and its reciprocal

Bigelow's specialized word, adapted from the archived
BigelowSpecializationExample and FourStrandBurauKernelCheck at 86a4e30.
The conclusions use the current Burau action directly. See
notes/four-strand-finite-tests.md.
-/

namespace Jones.TL₄.SpecializedSeed
open ArtinWord (inverseWord)

private def a : Crossing 3 := ⟨0,.positive⟩
private def b : Crossing 3 := ⟨1,.positive⟩
private def c : Crossing 3 := ⟨2,.positive⟩
private def neg (s : Crossing 3) : Crossing 3 := ⟨s.index,s.sign.flip⟩

private def psi : BraidWord 3 :=
  [neg a,neg a,neg a,neg b,neg b,neg c,b,c,c,c,c,neg b,c,b,a,b,c,c,b,neg a,neg b,neg c,neg c]

def word : BraidWord 3 :=
  let x := [a,b,a,b,a,b]
  let y := inverseWord psi ++ [b] ++ psi
  x ++ y ++ inverseWord x ++ inverseWord y

private def action (t : Rat) : BraidWord 3 → Vector Rat 3 → Vector Rat 3
  | [], u => u
  | s::w, u => Vector.ofFn (burauGenerator t t⁻¹ s (action t w u).get)

private theorem unpack (f : Column3 Rat) : (Vector.ofFn f).get = f := by
  funext j
  simp [Vector.get]
  congr 1

private theorem correct (t : Rat) (w : BraidWord 3) (v : Vector Rat 3) :
    (action t w v).get = burauWord t t⁻¹ w v.get := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [action,unpack,ih,burauWord]

private def basis (i : Fin 3) : Vector Rat 3 := Vector.ofFn (supported i 1)

theorem specialized (t : Rat) (h : t = 2 ∨ t = 1/2) (i : Fin 3) :
    burauWord t t⁻¹ word (supported i 1) = supported i 1 := by
  have check : ∀ j : Fin 3, action t word (basis j) = basis j := by
    rcases h with rfl | rfl <;> decide +kernel
  have col := correct t word (basis i)
  rw [check,basis,unpack] at col
  exact col.symm

theorem generic_witness :
    burauWord (3 : Rat) 3⁻¹ word (supported 0 1) 0 = -247922164830679 / 43046721 := by
  have check : (action 3 word (basis 0)).get 0 = -247922164830679 / 43046721 := by
    decide +kernel
  rw [correct,basis,unpack] at check
  exact check

end Jones.TL₄.SpecializedSeed
