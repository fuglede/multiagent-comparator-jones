import ArborescentTopology.FiveChoices

/-!
# Separating the first nonvanishing term in a power of an operator
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

variable {R : Type} [Ring R]

theorem fifth_expansion (y : R) :
    (1 + (5:ℕ) • y)^5 = 1 + (25:ℕ) • (y + (5:ℕ) •
      (y * ((2:ℕ) • y + (10:ℕ) • (y*y) + (25:ℕ) • (y*y*y) + (25:ℕ) • (y*y*y*y)))) := by
  noncomm_ring

theorem fifth_lift {d : ℕ} (a : 5 ∣ d) (x : R) :
    ∃ z, (1 + d • x)^5 = 1 + (5*d) • (x + (5:ℕ) • z) := by
  obtain ⟨t,rfl⟩ := a
  let y := t • x
  let w := (2:ℕ) • y + (10:ℕ) • (y*y) + (25:ℕ) • (y*y*y) + (25:ℕ) • (y*y*y*y)
  refine ⟨x*w,?_⟩
  rw [mul_smul,← mul_assoc,show (5:ℕ)*5 = 25 from rfl,mul_smul,smul_add,smul_comm t,
    ← smul_mul_assoc]
  exact fifth_expansion y

theorem prime_power {d : ℕ} (a : 5 ∣ d) (x : R) (k : ℕ) :
    ∃ z, (1 + d • x)^(5^k) = 1 + (5^k*d) • (x + (5:ℕ) • z) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨y,e⟩ := ih
    obtain ⟨v,u⟩ := fifth_lift (dvd_mul_of_dvd_right a (5^k)) (x + (5:ℕ) • y)
    refine ⟨y+v,?_⟩
    rw [pow_succ,pow_mul,e,u,mul_comm (5^k) 5,mul_assoc,smul_add (5:ℕ) y v,add_assoc x]

theorem ordinary_power {d : ℕ} (a : 5 ∣ d) (x : R) (k : ℕ) :
    ∃ z, (1 + d • x)^k = 1 + d • (k • x + (5:ℕ) • z) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,e⟩ := ih
    let y := k • x + (5:ℕ) • z
    obtain ⟨t,rfl⟩ := a
    refine ⟨z+t • (y*x),?_⟩
    rw [pow_succ,e]
    change (1 + (5*t) • y) * _ = _
    rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm (5*t)]
    rw [smul_add (5:ℕ) z,← mul_smul (5:ℕ) t (y*x),add_smul,one_smul]
    simp only [y,smul_add]
    abel

theorem first_term {d : ℕ} (a : 5 ∣ d) (x : R) (k n : ℕ) :
    ∃ z, (1 + d • x)^(5^k*n) = 1 + (5^k*d) • (n • x + (5:ℕ) • z) := by
  obtain ⟨y,e⟩ := prime_power a x k
  obtain ⟨v,u⟩ := ordinary_power (dvd_mul_of_dvd_right a (5^k)) (x + (5:ℕ) • y) n
  exact ⟨n • y + v,by rw [pow_mul,e,u,smul_add n,smul_comm n,smul_add (5:ℕ) (n • y),add_assoc]⟩

theorem unit_product {d : ℕ} (a : 5 ∣ d) (x y : R) (p q : ℕ) :
    ∃ z, (1+d • x)^p * (1+d • y)^q = 1 + (5:ℕ) • z := by
  obtain ⟨u,h⟩ := ordinary_power a x p
  obtain ⟨v,l⟩ := ordinary_power a y q
  rw [h,l]
  obtain ⟨t,rfl⟩ := a
  let m := t • (p • x + (5:ℕ) • u)
  let n := t • (q • y + (5:ℕ) • v)
  refine ⟨m+n+(5:ℕ) • (m*n),?_⟩
  rw [mul_smul,mul_smul]
  change (1+(5:ℕ) • m)*(1+(5:ℕ) • n) = _
  noncomm_ring

end Jones.Arborescent.Pillow.Geometry.FiveLetter
