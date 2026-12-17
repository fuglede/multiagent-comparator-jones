import ArborescentTopology.FiniteSplit

/-!
# The commutator trace for hyperbolic triples
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Triangle

open Complex

def angle (n : ℕ) := Real.pi / n
def trace (n : ℕ) := 2 * Real.cos (angle n)

def Hyperbolic (m n l : ℕ) := angle m + angle n + angle l < Real.pi

theorem angle_bounds {n : ℕ} (u : 2 ≤ n) : 0 < angle n ∧ angle n < Real.pi := by
  have p : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨div_pos Real.pi_pos p,div_lt_self Real.pi_pos
    (by exact_mod_cast (show 1 < n by omega))⟩

theorem angled_root {n : ℕ} (u : 2 ≤ n) :
    ∃ a : ℂ, Root a n ∧ a+a⁻¹ = (trace n : ℂ) := by
  let t := angle n
  have p : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have f := angle_bounds u
  have b : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi f.1 f.2
  refine ⟨exp (t*I),⟨exp_ne_zero _,?_,?_⟩,?_⟩
  · intro e
    rw [← exp_neg,← neg_mul,← ofReal_neg] at e
    have d := congrArg im e
    rw [exp_ofReal_mul_I_im,exp_ofReal_mul_I_im,Real.sin_neg] at d
    linarith
  · rw [← exp_nat_mul,← mul_assoc,show (n:ℂ) * t = Real.pi by
      rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,← ofReal_mul,show (n:ℝ)*t = Real.pi from
        mul_div_cancel₀ _ p.ne']]
    exact exp_pi_mul_I
  rw [← exp_neg,← neg_mul,← ofReal_neg]
  apply Complex.ext
  · rw [add_re,exp_ofReal_mul_I_re,exp_ofReal_mul_I_re,Real.cos_neg,ofReal_re]
    exact (two_mul _).symm
  rw [add_im,exp_ofReal_mul_I_im,exp_ofReal_mul_I_im,Real.sin_neg,ofReal_im,add_neg_cancel]

def discriminant (a b c : ℝ) := a^2+b^2+c^2+a*b*c-2

theorem hyperbolic_trace {m n l : ℕ} (u : 2 ≤ m) (v : 2 ≤ n) (w : 2 ≤ l)
    (h : Hyperbolic m n l) : 2 < discriminant (trace m) (trace n) (trace l) := by
  have p := angle_bounds u
  have q := angle_bounds v
  have r := angle_bounds w
  unfold Hyperbolic at h
  have j := Real.cos_lt_cos_of_nonneg_of_le_pi r.1.le
    (show Real.pi - (angle m + angle n) ≤ Real.pi by linarith) (by linarith)
  rw [Real.cos_pi_sub,Real.cos_add] at j
  have d := mul_pos (Real.sin_pos_of_pos_of_lt_pi p.1 p.2)
    (Real.sin_pos_of_pos_of_lt_pi q.1 q.2)
  have k : (Real.sin (angle m)*Real.sin (angle n))^2 <
      (Real.cos (angle l)+Real.cos (angle m)*Real.cos (angle n))^2 := by
    apply sq_lt_sq' <;> linarith
  rw [mul_pow,show Real.sin (angle m)^2 = 1 - Real.cos (angle m)^2 by
    linarith [Real.sin_sq_add_cos_sq (angle m)],
    show Real.sin (angle n)^2 = 1 - Real.cos (angle n)^2 by
    linarith [Real.sin_sq_add_cos_sq (angle n)]] at k
  unfold discriminant trace
  linarith

end Jones.Arborescent.Pillow.Geometry.Triangle
