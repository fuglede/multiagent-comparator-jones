import Proofs.FourStrandBurauDeterminant
import Proofs.ThreeStrandBurauDetection

/-!
# Four-braid unit Jones with zero folded trace at minus one

One integer test forces the folded normal form. Together with writhe
three and the challenge hypotheses this forces the standard Burau
action to have scalar fourth power at every regular rational parameter.
-/

namespace Jones.TL₄.HalfTwistFold
open Lean.Grind
open ArtinWord (ofWord Cyclic)
open BurauNormalForm (absoluteTrace fullTwists s reducedBurau Matrix)

def fold (w : BraidWord 3) : ArtinWord 2 := ofWord (w.map foldCrossing)

private theorem central_writhe (d : Int) :
    BurauNormalForm.writhe (fullTwists d) = 6*d := by
  have pos : BurauNormalForm.writhe BurauNormalForm.h = 6 := rfl
  have neg : BurauNormalForm.writhe BurauNormalForm.h⁻¹ = -6 := rfl
  cases d with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show Int.ofNat (k+1) = Int.ofNat k + 1 by rfl,
        BurauNormalForm.fullTwists_add_one, BurauNormalForm.writhe_mul, pos, ih]
      omega
  | negSucc k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show Int.negSucc (k+1) = Int.negSucc k - 1 by omega,
        BurauNormalForm.fullTwists_sub_one, BurauNormalForm.writhe_mul, neg, ih]
      omega

theorem form (w : BraidWord 3) (zero : absoluteTrace (fold w) = 0) :
    ∃ d : Int, writhe w = 6*d+3 ∧ Cyclic (fold w) (fullTwists d * s) := by
  obtain ⟨d,h⟩ := BurauNormalForm.exists_zero_trace_form (w.map foldCrossing) zero
  have hw := BurauNormalForm.writhe_cyclic h
  rw [BurauNormalForm.writhe_mul,central_writhe,show BurauNormalForm.writhe s = 3 from rfl,
    BurauNormalForm.writhe_ofWord,List.map_map] at hw
  exact ⟨d,hw,h⟩

theorem half_twist (w : BraidWord 3) (hw : writhe w = 3) (zero : absoluteTrace (fold w) = 0) :
    Cyclic (fold w) s := by
  obtain ⟨d,e,h⟩ := form w zero
  rw [show d = 0 by omega, BurauNormalForm.fullTwists_zero, ArtinWord.one_mul] at h
  exact h

private theorem toFold (w : BraidWord 3) (t ti : Rat) (inv : t*ti = 1) :
    foldedBurauMatrix t ti w = reducedBurau t ti inv (fold w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [foldedBurauMatrix_cons, ih]
    rfl

theorem trace_zero (w : BraidWord 3) (hw : writhe w = 3) (zero : absoluteTrace (fold w) = 0)
    (t : Rat) (ht : t ≠ 0) : foldedBurauTrace t t⁻¹ w = 0 := by
  have inv := Rat.mul_inv_cancel _ ht
  rw [← foldedBurauMatrix_trace, toFold _ _ _ inv,
    BurauNormalForm.reducedBurau_trace_cyclic t t⁻¹ inv (half_twist w hw zero)]
  let a : Matrix Rat := ⟨-t,1,0,1⟩
  let b : Matrix Rat := ⟨1,0,t,-t⟩
  change Matrix.trace (a * (b * (a * 1))) = 0
  simp only [Matrix.one_eq,Matrix.scalar,Matrix.trace,Matrix.mul_eq,Matrix.product,a,b]
  grind

/-- The positive full twist acts by t^4. A single integer folded trace
test suffices to force this same action for the fourth power. -/
theorem fourth (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (hw : writhe w = 3) (zero : absoluteTrace (fold w) = 0)
    (t : Rat) (ht : t ≠ 0) (hne : t ≠ -1) (v : Column3 Rat) (j : Fin 3) :
    let b := burauWord t t⁻¹ w
    b (b (b (b v))) j = t^4*v j :=
  unitJones_burau_fourth_of_zero_fold t ht hne w knot unit hw (trace_zero w hw zero t ht) v j

end Jones.TL₄.HalfTwistFold
