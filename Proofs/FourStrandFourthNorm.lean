import Proofs.FourStrandColorRun
import Proofs.QuadraticExtension

/-!
The reduced three-strand block at t = -i preserves a positive integral
form. Both coordinates of either diagonal entry lie in [-1,1].
-/

namespace Jones.TL₄.FourthRoot

open Lean.Grind Exchange
abbrev E := Quadratic (-1 : Int)
abbrev t : E := ⟨0,-1⟩
abbrev ti : E := ⟨0,1⟩

theorem inv : t*ti = 1 := by decide +kernel

/-- Powers of i, the value of y = -t. -/
def phase (e : Int) : E :=
  if e%4 = 0 then 1 else if e%4 = 1 then ti else if e%4 = 2 then -1 else t

private theorem residue (n : Int) : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega

theorem phase_add (a b : Int) : phase (a+b) = phase a * phase b := by
  rw [show phase (a+b) = phase (a%4+b%4) by unfold phase; rw [← Int.add_emod]]
  rcases residue a with h|h|h|h <;> rcases residue b with k|k|k|k <;>
    simp only [phase,h,k] <;> decide +kernel

def power (e : Int) : E := phase (-e)

theorem power_add (a b : Int) : power (a+b) = power a * power b := by
  unfold power
  rw [show -(a+b) = -a + -b by omega, phase_add]

def sum (e : Int) : E :=
  if e%4 = 0 then 0 else if e%4 = 1 then 1 else if e%4 = 2 then ⟨1,1⟩ else ti

private theorem sum_step (e : Int) :
    sum (1+e) = 1-t*sum e ∧ sum (-1+e) = ti-ti*sum e := by
  have eq (a : Int) : sum (a+e) = sum (a+e%4) := by
    unfold sum
    rw [Int.add_emod, Int.add_emod a (e%4), Int.emod_emod]
  rw [eq,eq (-1)]
  rcases residue e with h|h|h|h <;> simp only [sum,h] <;> decide +kernel

theorem run_sum (l : List Sign) :
    MiddlePowers.coeff t ti l = sum (MiddlePowers.exponent l) := by
  induction l with
  | nil => decide +kernel
  | cons s l ih =>
    rw [show MiddlePowers.exponent (s::l) = s.exponent+MiddlePowers.exponent l from rfl]
    cases s <;> simp only [MiddlePowers.coeff, ih, Sign.exponent, (sum_step _).1, (sum_step _).2]

theorem determinant (g : BraidWord 2) :
    let m := block t ti g
    m.a*m.d-m.b*m.c = phase (exponent g) := by
  induction g with
  | nil => decide +kernel
  | cons l g ih =>
    obtain ⟨i,s⟩ := l
    dsimp only at ih
    rw [show exponent (⟨i,s⟩::g) = s.exponent+exponent g from rfl, phase_add]
    have a : phase 1 = -t := by decide +kernel
    have b : phase (-1) = -ti := by decide +kernel
    by_cases h : i.val = 0 <;> cases s <;>
      simp only [block, step, h, ite_true, ite_false, Sign.exponent, a, b] <;> grind only

private def norm (x : E) := x.real*x.real+x.imag*x.imag

private def energy (x y : E) := norm (x-y)+norm (x-ti*y)

theorem real_add (x y : E) : (x+y).real = x.real+y.real := rfl
theorem imag_add (x y : E) : (x+y).imag = x.imag+y.imag := rfl
theorem real_sub (x y : E) : (x-y).real = x.real + -y.real := rfl
theorem imag_sub (x y : E) : (x-y).imag = x.imag + -y.imag := rfl
theorem real_mul (x y : E) : (x*y).real = x.real*y.real+(-1)*x.imag*y.imag := rfl
theorem imag_mul (x y : E) :
    (x*y).imag = x.real*y.imag+x.imag*y.real+0*x.imag*y.imag := rfl
private theorem real_neg (x : E) : (-x).real = -x.real := rfl
private theorem imag_neg (x : E) : (-x).imag = -x.imag := rfl

private theorem energies (x y : E) :
    energy (-t*x+y) y = energy x y ∧
    energy (-ti*x+ti*y) y = energy x y ∧
    energy x (t*x-t*y) = energy x y ∧
    energy x (x-ti*y) = energy x y ∧
    energy x y = norm x + norm (x-(1+ti)*y) ∧
    energy x y = norm y + norm (y-(1+t)*x) := by
  simp only [energy, norm, real_add, imag_add, real_sub, imag_sub, real_mul, imag_mul,
    real_neg, imag_neg, t, ti, show (1:E) = ⟨1,0⟩ from rfl]
  grind only

private theorem columns (g : BraidWord 2) :
    let m := block t ti g
    energy m.a m.c = 2 ∧ energy m.b m.d = 2 := by
  induction g with
  | nil => decide +kernel
  | cons l g ih =>
    obtain ⟨i,s⟩ := l
    obtain ⟨h1,h2,h3,h4,_⟩ := energies (block t ti g).a (block t ti g).c
    obtain ⟨k1,k2,k3,k4,_⟩ := energies (block t ti g).b (block t ti g).d
    dsimp only at ih
    by_cases h : i.val = 0 <;> cases s <;>
      simp only [block, step, h, ite_true, ite_false, h1,h2,h3,h4,k1,k2,k3,k4] <;> exact ih

private theorem sq (x : Int) : 0 ≤ x*x := by
  have := OrderedRing.sq_nonneg (a := x)
  simpa only [Semiring.pow_two] using this

private theorem small (x : Int) (h : x*x ≤ 2) : -1 ≤ x ∧ x ≤ 1 := by
  by_cases a : 2 ≤ x
  · have := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 2) a
    omega
  by_cases b : x ≤ -2
  · have q := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 2) (by omega : 2 ≤ -x)
    rw [Int.neg_mul_neg] at q
    omega
  omega

private theorem bound (x y : E) (h : norm x + norm y = 2) :
    -1 ≤ x.real ∧ x.real ≤ 1 ∧ -1 ≤ x.imag ∧ x.imag ≤ 1 := by
  unfold norm at h
  have := sq y.real
  have := sq y.imag
  have r := sq x.real
  have i := sq x.imag
  exact ⟨(small _ (by omega : x.real*x.real ≤ 2)).1, (small _ (by omega : x.real*x.real ≤ 2)).2,
    small _ (by omega : x.imag*x.imag ≤ 2)⟩

/-- A coordinate bound for arbitrary signed three-braids at the fourth root. -/
theorem trace_bound (g : BraidWord 2) :
    let x := (block t ti g).trace
    (-2) ≤ x.real ∧ x.real ≤ 2 ∧ -2 ≤ x.imag ∧ x.imag ≤ 2 := by
  obtain ⟨l,r⟩ := columns g
  rw [(energies _ _).2.2.2.2.1] at l
  rw [(energies _ _).2.2.2.2.2] at r
  have hl := bound _ _ l
  have hr := bound _ _ r
  simp only [Block.trace, real_add, imag_add]
  omega

end Jones.TL₄.FourthRoot
