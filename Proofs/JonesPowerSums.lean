import Proofs.FiniteRingSum

/-!
# Finite spectral tests for unit Jones on powers

For a list of eigenvalues, Newton's identities relate the power sums
to the coefficients of the product of (1 - x z). No simplicity of the
spectrum is needed. The prime-power trace test uses only exponents
through the length of the list.
-/

namespace Jones.PowerSums

open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast

variable {K : Type} [CommRing K]

def powers : List K → Nat → K
  | [], _ => 0
  | x::l, n => x^n + powers l n

/-- Coefficient of z^n in the product of (1 - x z) over the list. -/
def coeff : List K → Nat → K
  | _, 0 => 1
  | [], _+1 => 0
  | x::l, n+1 => coeff l (n+1) - x * coeff l n

theorem beyond (l : List K) (n : Nat) (big : l.length < n) :
    coeff l n = 0 := by
  induction l generalizing n with
  | nil => cases n with
    | zero => omega
    | succ k => rfl
  | cons x l ih =>
    cases n with
    | zero => omega
    | succ k =>
      simp only [List.length_cons] at big
      rw [coeff, ih _ (by omega), ih k (by omega)]
      grind

/-- Sum over i+j=n, j positive. -/
def conv (f g : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => f 0*g (n+1)+conv (fun i => f (i+1)) g n

private theorem left (f g h : Nat → K) (x : K) (n : Nat) :
    conv (fun i => f i - x*h i) g n = conv f g n - x*conv h g n := by
  induction n generalizing f h with
  | zero => simp [conv]; grind
  | succ n ih =>
    simp only [conv]
    rw [ih (fun i => f (i+1)) (fun i => h (i+1))]
    grind only

private theorem right (f g h : Nat → K) (n : Nat) :
    conv f (fun i => g i+h i) n = conv f g n + conv f h n := by
  induction n generalizing f with
  | zero => simp [conv]; grind
  | succ n ih =>
    simp only [conv]
    rw [ih]
    grind only

private theorem geometric (f : Nat → K) (x : K) (n : Nat) :
    conv f (fun i => x^i) (n+1) = x*f n + x*conv f (fun i => x^i) n := by
  induction n generalizing f with
  | zero => simp only [conv]; grind
  | succ n ih =>
    rw [conv, ih, conv.eq_2 f _ n, Semiring.pow_succ x (n+1)]
    grind only

private theorem add_root (x : K) (l : List K) (g : Nat → K) (n : Nat) :
    conv (coeff (x::l)) g (n+1) = conv (coeff l) g (n+1) - x * conv (coeff l) g n := by
  rw [conv,conv.eq_2 (coeff l) _ n]
  simp only [coeff]
  rw [left (fun i => coeff l (i+1)) g (coeff l)]
  grind only

theorem newton (l : List K) (n : Nat) :
    conv (coeff l) (powers l) n + (n : K) * coeff l n = 0 := by
  induction l generalizing n with
  | nil =>
    have zero (f : Nat → K) (i : Nat) : conv f (powers ([] : List K)) i = 0 := by
      induction i generalizing f with
      | zero => rfl
      | succ i ih => rw [conv,ih,powers]; grind
    rw [zero]
    cases n <;> simp only [coeff,Semiring.natCast_zero] <;> grind
  | cons x l ih =>
    cases n with
    | zero => rw [conv,Semiring.natCast_zero]; grind
    | succ k =>
      rw [show powers (x::l) = (fun i => x^i + powers l i) from rfl, add_root, right,
        right,geometric,coeff,Semiring.natCast_succ]
      have h := ih k
      have hh := ih (k+1)
      rw [Semiring.natCast_succ] at hh
      grind only

private theorem conv_vanish (f g : Nat → K) (n : Nat)
    (h : ∀ i j : Nat, i+j=n → 0 < j → f i * g j = 0) : conv f g n = 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [conv, h 0 (n+1) (by omega) (by omega), Semiring.add_comm (0 : K), Semiring.add_zero]
    apply ih
    intro i j eq pos
    exact h (i+1) j (by omega) pos

def CancelNat (K : Type) [CommRing K] : Prop :=
  ∀ (n : Nat), 0 < n → ∀ x : K, (n : K)*x = 0 → x = 0

/-- A finite collection of power-sum tests forces a sparse polynomial. -/
theorem sparse (l : List K) (p : Nat) (cancel : CancelNat K)
    (checks : ∀ n : Nat, n ≤ l.length → ¬ p ∣ n → powers l n = 0) :
    ∀ n : Nat, ¬ p ∣ n → coeff l n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro nd
    by_cases small : n ≤ l.length
    · have h := newton l n
      have nz : 0 < n := Nat.pos_of_ne_zero (fun e => nd (e ▸ Nat.dvd_zero p))
      apply cancel n nz
      have c : conv (coeff l) (powers l) n = 0 := by
        apply conv_vanish
        intro i j eq pos
        by_cases jp : p ∣ j
        · have ip : ¬ p ∣ i := fun hi => nd (eq ▸ Nat.dvd_add hi jp)
          rw [ih i (by omega) ip, Semiring.zero_mul]
        · rw [checks j (by omega) jp, Semiring.mul_zero]
      rw [c, Semiring.add_comm (0 : K), Semiring.add_zero] at h
      exact h
    · exact beyond l n (by omega)

/-- Conversely the sparse polynomial forces all the required traces. -/
theorem vanish (l : List K) (p : Nat)
    (sp : ∀ n : Nat, ¬ p ∣ n → coeff l n = 0) :
    ∀ n : Nat, ¬ p ∣ n → powers l n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro nd
    cases n with
    | zero => exact (nd (Nat.dvd_zero p)).elim
    | succ n =>
      have c : conv (fun i => coeff l (i+1)) (powers l) n = 0 := by
        apply conv_vanish
        intro i j eq pos
        by_cases jp : p ∣ j
        · have ip : ¬ p ∣ i+1 := fun hi =>
            nd (show i+1+j=n+1 by omega ▸ Nat.dvd_add hi jp)
          rw [sp (i+1) ip, Semiring.zero_mul]
        · rw [ih j (by omega) jp, Semiring.mul_zero]
      have h := newton l (n+1)
      rw [conv, c, sp _ nd, coeff, Semiring.one_mul, Semiring.mul_zero,
        Semiring.add_zero, Semiring.add_zero] at h
      exact h

theorem finite_test (l : List K) (p : Nat) (cancel : CancelNat K) :
    (∀ n : Nat, n ≤ l.length → ¬ p ∣ n → powers l n = 0) ↔
    (∀ n : Nat, ¬ p ∣ n → powers l n = 0) :=
  ⟨fun h => vanish l p (sparse l p cancel h), fun h n _ => h n⟩

end Jones.PowerSums
