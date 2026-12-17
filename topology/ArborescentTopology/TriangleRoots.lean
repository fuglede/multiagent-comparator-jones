import ArborescentTopology.TrigonometricImports
import ArborescentTopology.FillingTest

/-!
# Half-angle roots and scalar powers of determinant-one matrices
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Triangle

open Complex

/-- A root with distinct reciprocal, so the recurrence has two distinct roots. -/
structure Root (a : ℂ) (n : ℕ) : Prop where
  ne : a ≠ 0
  distinct : a ≠ a⁻¹
  power : a ^ n = -1

theorem root (n : ℕ) (u : 2 ≤ n) : ∃ a : ℂ, Root a n := by
  let t := Real.pi / n
  have p : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have f : t < Real.pi := div_lt_self Real.pi_pos
    (by exact_mod_cast (show 1 < n by omega))
  have b := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos p) f
  refine ⟨exp (t*I),exp_ne_zero _,?_,?_⟩
  · intro e
    rw [← exp_neg,← neg_mul,← ofReal_neg] at e
    have d := congrArg im e
    rw [exp_ofReal_mul_I_im,exp_ofReal_mul_I_im,Real.sin_neg] at d
    linarith
  rw [← exp_nat_mul,← mul_assoc,show (n:ℂ) * t = Real.pi by
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,← ofReal_mul,show (n:ℝ)*t = Real.pi from
      mul_div_cancel₀ _ p.ne']]
  exact exp_pi_mul_I

abbrev Pair := ℂ × ℂ

def Recurrence (f : Pair → Pair) (r : ℂ) :=
  ∀ x, f (f x) = r • f x - x

theorem first_order {f : Pair → Pair} {a b : ℂ}
    (h : Recurrence f (a + b)) (u : a * b = 1) (x : Pair) (k : ℕ) :
    f^[k+1] x - b • f^[k] x = (a ^ k) • (f x - b • x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_smul,← ih,smul_sub,smul_smul,u,one_smul,
      Function.iterate_succ_apply' f (k+1),Function.iterate_succ_apply' f k,h,
      add_smul]
    abel

theorem Root.iterate {a : ℂ} {n : ℕ} (u : Root a n) {f : Pair → Pair}
    (h : Recurrence f (a + a⁻¹)) (x : Pair) : f^[n] x = -x := by
  have p := first_order h (mul_inv_cancel₀ u.ne) x n
  have q := first_order (a := a⁻¹) (b := a) (by rwa [add_comm]) (inv_mul_cancel₀ u.ne) x n
  rw [u.power,neg_one_smul] at p
  rw [inv_pow,u.power,inv_neg,inv_one,neg_one_smul] at q
  apply eq_neg_of_add_eq_zero_left
  apply (smul_eq_zero (M := Pair) (r := a - a⁻¹)).mp _ |>.resolve_left
    (sub_ne_zero.mpr u.distinct)
  rw [sub_smul,smul_add,smul_add]
  have r := congrArg₂ (· - ·) p q
  exact sub_eq_zero.mp (by
    rw [← sub_eq_zero] at r
    convert r using 1
    abel)

end Jones.Arborescent.Pillow.Geometry.Triangle
