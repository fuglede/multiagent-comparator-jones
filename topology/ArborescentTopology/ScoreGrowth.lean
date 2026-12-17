import ArborescentTopology.CycleNumbers

/-!
# Exponential growth of the number of representations for every choice of hands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

def entries (p q : ℕ) : Scores := (step 1 ^ p * step (-1) ^ q) delta

theorem increase (p q) (r : ℤ) :
    entries (p+1) q r = entries p q r + (choices:ℤ)*entries p q (r-1) := by
  rw [entries,pow_succ',mul_assoc]
  exact step_apply ..

theorem decrease (p q) (r : ℤ) :
    entries p (q+1) r = entries p q r + (choices:ℤ)*entries p q (r-(-1)) := by
  rw [entries,pow_succ',← mul_assoc,((step_commutes ..).pow_left p).eq,mul_assoc]
  exact step_apply ..

theorem reach (p q : ℕ) (r : ℤ) :
    0 ≤ entries p q r ∧
    ∀ z : ℤ, -(q:ℤ) ≤ z → z ≤ p → 5 ∣ r-z → 0 < entries p q r := by
  have v := choices_pos
  induction p generalizing r with
  | zero =>
    induction q generalizing r with
    | zero =>
      simp only [entries,pow_zero,one_mul,AddMonoid.End.one_apply,delta,Int.natCast_zero]
      constructor
      · split <;> omega
      intro z a b h
      rw [show z = 0 by omega,sub_zero] at h
      rw [ite_eq_left h]
      omega
    | succ q ih =>
      rw [decrease]
      have x := ih r
      have y := ih (r-(-1))
      constructor
      · exact add_nonneg x.1 (mul_nonneg (by positivity) y.1)
      intro z a b h
      by_cases d : -(q:ℤ) ≤ z
      · exact add_pos_of_pos_of_nonneg (x.2 z d b h) (mul_nonneg (by positivity) y.1)
      exact add_pos_of_nonneg_of_pos x.1 (mul_pos (by positivity)
        (y.2 (z+1) (by omega) (by omega) (by rwa [show r-(-1)-(z+1) = r-z by omega])))
  | succ p ih =>
    rw [increase]
    have x := ih r
    have y := ih (r-1)
    constructor
    · exact add_nonneg x.1 (mul_nonneg (by positivity) y.1)
    intro z a b h
    by_cases d : z ≤ (p:ℤ)
    · exact add_pos_of_pos_of_nonneg (x.2 z a d h) (mul_nonneg (by positivity) y.1)
    exact add_pos_of_nonneg_of_pos x.1 (mul_pos (by positivity)
      (y.2 (z-1) (by omega) (by omega) (by rwa [show r-1-(z-1) = r-z by omega])))

theorem full_support (p q : ℕ) (u : 4 ≤ p+q) (r : ℤ) : 1 ≤ entries p q r := by
  have v := (reach p q r).2 ((r+q)%5-q) (by omega) (by omega) (by omega)
  omega

theorem step_lower {x y : ℤ} {k : ℕ} (a : 6^k ≤ x) (b : 6^k ≤ y) :
    6^(k+1) ≤ x + (choices:ℤ)*y := by
  have t : (5:ℤ) ≤ choices := by exact_mod_cast Nat.le_of_dvd choices_pos choices_dvd
  rw [pow_succ]
  linarith [mul_le_mul t b (by positivity) (by positivity)]

theorem growth (k p q : ℕ) (u : p+q = k+4) (r : ℤ) : 6^k ≤ entries p q r := by
  induction k generalizing p q r with
  | zero =>
    rw [pow_zero]
    exact full_support p q (by omega) r
  | succ k ih =>
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        rw [decrease]
        exact step_lower (ih _ _ (by omega) _) (ih _ _ (by omega) _)
    | succ p =>
      rw [increase]
      exact step_lower (ih _ _ (by omega) _) (ih _ _ (by omega) _)

theorem tally_growth {n p : ℕ} (h : 4 ≤ n) (b : p ≤ n) : 6^(n-4) ≤ tally n p :=
  growth _ p (n-p) (by omega) 1

end Jones.Arborescent.Pillow.Geometry.FiveLetter
