import Proofs.IntegerLaurentCoefficientBand

/-! Pack truncated integer coefficient bands at any width. -/

namespace Jones.SparseLaurent

open Lean.Grind

/-- Pack coefficients from constant term upward, stopping at the width. -/
def packCoefficients (base : Int) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, values => values 0+base*packCoefficients base n (fun j => values (j+1))

theorem packCoefficients_add (base : Int) (n : Nat) (a b : Nat → Int) :
    packCoefficients base n (fun k => a k+b k) =
      packCoefficients base n a+packCoefficients base n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [packCoefficients,ih,Int.mul_add]
    omega

theorem packCoefficients_scale (base coeff : Int) (n : Nat) (a : Nat → Int) :
    packCoefficients base n (fun k => coeff*a k) = coeff*packCoefficients base n a := by
  induction n generalizing a with
  | zero => simp [packCoefficients]
  | succ n ih =>
    simp only [packCoefficients,ih,Int.mul_add]
    grind only

theorem packCoefficients_congr (base : Int) (n : Nat) (a b : Nat → Int)
    (same : ∀ i < n, a i = b i) : packCoefficients base n a = packCoefficients base n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [packCoefficients,same 0 (by omega)]
    rw [ih _ _ (by intro i lt; exact same (i+1) (by omega))]

private theorem packCoefficients_extend (base : Int) (n : Nat) (a : Nat → Int) :
    packCoefficients base (n+1) a = packCoefficients base n a+base^n*a n := by
  induction n generalizing a with
  | zero => simp [packCoefficients]
  | succ n ih =>
    rw [packCoefficients, packCoefficients.eq_2 base a n, ih]
    simp only [Int.pow_succ]
    grind only

private theorem packCoefficients_convolution_step (base : Int) (n : Nat) (a b : Nat → Int) :
    packCoefficients base (n+1) (upperConvolution a b) =
      a 0*packCoefficients base (n+1) b+
        base*packCoefficients base n (upperConvolution (fun k => a (k+1)) b) := by
  simp only [packCoefficients,upperConvolution,packCoefficients_add,packCoefficients_scale]
  rw [Int.mul_add]
  grind only

/-- Truncating a convolution has the same packed residue as multiplication. -/
theorem packCoefficients_convolution_emod (base : Int) (n : Nat) (a b : Nat → Int) :
    packCoefficients base n (upperConvolution a b) % base^n =
      (packCoefficients base n a*packCoefficients base n b) % base^n := by
  apply Eq.symm
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  induction n generalizing a b with
  | zero => simp [packCoefficients]
  | succ n ih =>
    obtain ⟨factor,eq⟩ := ih (fun k => a (k+1)) b
    refine ⟨factor+packCoefficients base n (fun k => a (k+1))*b n,?_⟩
    rw [packCoefficients_convolution_step,packCoefficients.eq_2 base a n]
    have reduced : (a 0+base*packCoefficients base n (fun k => a (k+1)))*
        packCoefficients base (n+1) b -
        (a 0*packCoefficients base (n+1) b+
          base*packCoefficients base n (upperConvolution (fun k => a (k+1)) b)) =
        base*(packCoefficients base n (fun k => a (k+1))*packCoefficients base (n+1) b-
          packCoefficients base n (upperConvolution (fun k => a (k+1)) b)) := by
      grind only
    rw [reduced,packCoefficients_extend base n b,Int.mul_add]
    have regroup : ∀ (x y z : Int), x+y-z = (x-z)+y := by
      intro x y z
      omega
    rw [regroup,eq,Int.pow_succ]
    grind only

/-- The residue at a smaller width ignores all higher coefficients. -/
theorem packCoefficients_emod_of_le (base : Int) (m n : Nat) (a : Nat → Int) (le : m ≤ n) :
    packCoefficients base n a % base^m = packCoefficients base m a % base^m := by
  induction le with
  | refl => rfl
  | @step n le ih =>
    have powDvd : base^m ∣ base^n := by
      refine ⟨base^(n-m),?_⟩
      rw [← Int.pow_add, Nat.add_sub_of_le le]
    obtain ⟨factor,eq⟩ := powDvd
    have product : base^m ∣ base^n*a n := ⟨factor*a n,by rw [eq,Int.mul_assoc]⟩
    have zero := Int.emod_eq_zero_of_dvd product
    rw [packCoefficients_extend, Int.add_emod, ih, zero]
    simp

end Jones.SparseLaurent
