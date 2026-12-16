import Proofs.ConwayMain

/-!
Scalar Laurent evaluation on the actual bracket. Repeated and
cancelling exponents are allowed. The formulas of Section 8 will
be proved for every nonzero rational specialization of A.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace FamilyPoly
open Laurent Examples

def total : Poly → (Int → Rat) → Rat
  | [], _ => 0
  | (a,n)::p, f => (a:Rat)*f n + total p f

def ev (p : Poly) (a : Rat) := total p (fun n => a^n)

theorem scalar (p : Poly) (f : Int → Rat) (k : Int) :
    total p f = (coeff p k:Rat) * f k + total p (fun n => if n = k then 0 else f n) := by
  unfold coeff
  induction p with
  | nil => simp only [weight,total]; grind
  | cons u p i =>
    obtain ⟨b,j⟩ := u
    by_cases h : j = k
    · simp [weight,total,h,i]; grind
    · simp [weight,total,h,i]; grind

theorem missing (p : Poly) (f : Int → Rat) (h : ∀ k, coeff p k = 0 ∨ f k = 0) :
    total p f = 0 := by
  induction p generalizing f with
  | nil => rfl
  | cons v t ih =>
    obtain ⟨a,n⟩ := v
    rw [scalar _ _ n]
    have m : (coeff ((a,n)::t) n:Rat) * f n = 0 := by
      rcases h n with e|e <;> rw [e] <;> grind
    rw [m,total]
    simp only [ite_true,Rat.mul_zero,Rat.zero_add]
    apply ih
    intro k
    by_cases g : n = k
    · simp [← g]
    · have l := h k
      simp [coeff,weight,g] at l
      unfold coeff
      grind

theorem ev_add (p q : Poly) (a : Rat) : ev (p++q) a = ev p a + ev q a := by
  unfold ev
  induction p with
  | nil => simp [total]; grind
  | cons v p i => obtain ⟨_,_⟩ := v; simp only [List.cons_append,total,i]; grind

variable {a : Rat} {p q : Poly}

theorem ev_times (u : a ≠ 0) (b n : Int) (p : Poly) :
    ev (times b n p) a = b*a^n * ev p a := by
  unfold ev
  induction p with
  | nil => simp [times,total]
  | cons v p i =>
    obtain ⟨c,m⟩ := v
    rw [times,total,total,i,Rat.zpow_add u]
    grind

theorem ev_prod (u : a ≠ 0) (p q : Poly) : ev (product p q) a = ev p a * ev q a := by
  induction p with
  | nil => simp [product,ev,total]
  | cons v p i =>
    obtain ⟨c,m⟩ := v
    rw [product,ev_add,ev_times u,i]
    unfold ev
    rw [total]
    grind

theorem ev_eq (u : a ≠ 0) (h : ∀ n, coeff p n = coeff q n) : ev p a = ev q a := by
  have E := missing (p ++ times (-1) 0 q) (fun n => a^n) fun n => by
    left
    rw [coeff,weight_add,weight_times]
    simp only [Int.zero_add]
    have := h n; unfold coeff at this; grind
  change ev _ a = 0 at E
  rw [ev_add,ev_times u] at E
  simp at E; grind

def A (x : Expr) (a : Rat) := ev (bracket x).1 a
def B' (x : Expr) (a : Rat) := ev (bracket x).2 a
def delta (a : Rat) := ev loop a
def den (x : Expr) (a : Rat) := A x a + delta a * B' x a

theorem mul_sum (u : a ≠ 0) (x y : Expr) :
    A (.sum x y) a = A x a * A y a ∧
    B' (.sum x y) a = A x a*B' y a + B' x a*A y a + delta a*B' x a*B' y a := by
  simp only [A,B',bracket,compose,ev_add,ev_prod u,delta]
  grind

theorem den_sum (u : a ≠ 0) (x y : Expr) :
    den (.sum x y) a = den x a * den y a := by
  unfold den
  rw [(mul_sum u x y).1,(mul_sum u x y).2]
  grind

theorem delta_eq (a : Rat) : delta a = -(a^2) - a⁻¹^2 := by
  unfold delta loop ev
  by_cases u : a = 0
  · subst a; decide +kernel
  rw [total,total,total,show (-2:Int) = (-1:Int)+(-1) by decide,Rat.zpow_add u,
    Rat.zpow_neg a 1,Rat.zpow_one]
  rw [show (2:Int) = 1+1 by decide,Rat.zpow_add u,Rat.zpow_one]
  grind

theorem twists_step (u : a ≠ 0) (x : Expr) :
    A (.down x) a = a⁻¹*A x a ∧ A (.back x) a = a*A x a ∧
    den (.down x) a = -a^3*den x a ∧ den (.back x) a = -(a⁻¹^3)*den x a := by
  have g : ev [(1,1)] a = a := by simp [ev,total]; grind
  have h : ev [(1,-1)] a = a⁻¹ := by unfold ev; rw [total,total,Rat.zpow_neg,Rat.zpow_one]; grind
  have t := Rat.mul_inv_cancel _ u
  unfold den A B'
  simp only [bracket,compose,positive,negative,ev_add,ev_prod u,g,h,← delta.eq_def,delta_eq]
  grind

end FamilyPoly
end Jones.Arborescent.Raw
