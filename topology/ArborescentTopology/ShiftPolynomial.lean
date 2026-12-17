import ArborescentTopology.ExactPolynomial

/-!
# Characteristic polynomial of a cyclic permutation on the components
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

def rotation (n : ℕ) := shift n 1

theorem rotation_pow (n k : ℕ) (f : Regular n) (i : ZMod n) :
    (rotation n ^ k) f i = f (i + k) := by
  induction k generalizing f i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_apply_eq_comp,ih,Nat.cast_succ,← add_assoc]
    simp [rotation,shift]

theorem rotation_order (n : ℕ) : rotation n ^ n = 1 := by
  apply LinearMap.ext
  intro f
  funext i
  rw [rotation_pow,ZMod.natCast_self,add_zero]
  rfl

theorem rotation_faithful {n : ℕ} (p : ℚ[X]) (k : p.natDegree < n)
    (e : aeval (rotation n) p = 0) : p = 0 := by
  ext i
  rw [coeff_zero]
  by_cases b : i < n
  · let f : Regular n := fun j => if j.val = i then 1 else 0
    rw [aeval_eq_sum_range' k] at e
    have q := congrArg (fun T : Module.End ℚ (Regular n) => T f 0) e
    simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
      rotation_pow,zero_add,LinearMap.zero_apply,Pi.zero_apply] at q
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr b)] at q
    · simpa [f,ZMod.val_natCast_of_lt b] using q
    intro j h t
    simp [f,ZMod.val_natCast_of_lt (Finset.mem_range.mp h),t]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem shift_polynomial (n : ℕ) [NeZero n] : (rotation n).charpoly = X^n - 1 := by
  let T := rotation n
  have a : T.charpoly.Monic := LinearMap.charpoly_monic T
  have b : (X^n - 1 : ℚ[X]).Monic := by
    simpa using monic_X_pow_sub_C (1:ℚ) (NeZero.ne n)
  have t : T.charpoly.natDegree = n := by
    rw [LinearMap.charpoly_natDegree]
    exact (Module.finrank_pi ℚ).trans (ZMod.card _)
  have d : (X^n - 1 : ℚ[X]).natDegree = n := by
    simpa using natDegree_X_pow_sub_C (n := n) (1:ℚ)
  apply sub_eq_zero.mp
  by_contra e
  have j := degree_sub_lt_left (show T.charpoly.degree = (X^n-1 : ℚ[X]).degree by
    rw [degree_eq_natDegree a.ne_zero,degree_eq_natDegree b.ne_zero,t,d])
    a.ne_zero (a.leadingCoeff.trans b.leadingCoeff.symm)
  apply e
  apply rotation_faithful (n := n)
  · exact (natDegree_lt_natDegree e j).trans_eq t
  rw [map_sub,map_sub,map_one,map_pow,aeval_X,rotation_order,
    LinearMap.aeval_self_charpoly,sub_self,sub_self]

theorem component_polynomial {B : Type} [TopologicalSpace B] {c : Cochain B ℤ} {n : ℤ}
    (h : Closed c) (a : Indexing c n) (k : n ≠ 0) [Module.Finite ℚ (H0 (Sheet c))] :
    (actionZero h 1).charpoly = X^n.natAbs - 1 := by
  let _ : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr k⟩
  rw [← shift_polynomial n.natAbs]
  exact (intertwines _ _ a.equivalence (fun v => (a.permutation h 1 v).symm)).symm

end Jones.Arborescent.Pillow.Geometry.Alexander
