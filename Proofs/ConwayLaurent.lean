import Proofs.ConwayRawDetect

/-!
Laurent polynomials in A = exp((iπ+h)/4) represented by finite sums.
Coefficients can be repeated or cancel. All tests are on the *total*
coefficient at each exponent. No normal-form or support assumptions.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Laurent

abbrev Poly := List (Int × Int)  -- coefficient, exponent
def weight : Poly → (Int → Int) → Int
  | [], _ => 0
  | (a,n)::t, f => a*f n + weight t f

def coeff (p : Poly) (k : Int) := weight p (fun n => if n = k then 1 else 0)

def atom (a n : Int) : J := ⟨a,(a:Rat)*n/4,(a:Rat)*n^2/32⟩
def jet : Poly → J
  | [] => zero
  | (a,n)::t => add (atom a n) (jet t)

theorem moments (p : Poly) : jet p =
    ⟨weight p (fun _ => 1),(weight p id:Rat)/4,(weight p (fun n => n^2):Rat)/32⟩ := by
  induction p with
  | nil => apply eqJ <;> decide +kernel
  | cons h t ih =>
    obtain ⟨a,n⟩ := h
    rw [jet,ih]
    apply eqJ <;> simp only [add,weight,atom,id] <;> grind

theorem separate (p : Poly) (f : Int → Int) (k : Int) :
    weight p f = coeff p k * f k + weight p (fun n => if n = k then 0 else f n) := by
  unfold coeff
  induction p with
  | nil => simp [weight]
  | cons h t ih =>
    obtain ⟨a,n⟩ := h
    by_cases v : n = k
    · simp [weight,v,ih]; grind
    · simp [weight,v,ih]; grind

theorem vanish (p : Poly) (f : Int → Int) (h : ∀ k, coeff p k = 0 ∨ f k = 0) :
    weight p f = 0 := by
  induction p generalizing f with
  | nil => rfl
  | cons v t ih =>
    obtain ⟨a,n⟩ := v
    rw [separate _ _ n]
    have m := Int.mul_eq_zero.mpr (h n)
    rw [m,weight]
    simp only [ite_true,Int.mul_zero,Int.zero_add]
    apply ih
    intro k
    by_cases g : n = k
    · simp [← g]
    · have l := h k
      simp [coeff,weight,g] at l
      unfold coeff
      grind

theorem single (p : Poly) (a k : Int)
    (h : ∀ n, coeff p n = if n = k then a else 0) (f : Int → Int) :
    weight p f = a * f k := by
  rw [separate p f k,h]
  have z : weight p (fun n => if n = k then 0 else f n) = 0 := by
    apply vanish
    intro n
    rw [h]; split <;> simp_all
  simp [z]

theorem single_jet (p : Poly) (a k : Int)
    (h : ∀ n, coeff p n = if n = k then a else 0) : jet p = atom a k := by
  rw [moments,single p a k h,single p a k h,single p a k h]
  apply eqJ <;> simp only [atom,id] <;> grind

def times (a n : Int) : Poly → Poly
  | [] => []
  | (b,m)::p => (a*b,n+m)::times a n p

def product : Poly → Poly → Poly
  | [], _ => []
  | (a,n)::p, q => times a n q ++ product p q

theorem jet_add (p q : Poly) : jet (p++q) = add (jet p) (jet q) := by
  induction p with
  | nil => apply eqJ <;> simp [jet,zero,add] <;> grind
  | cons a t ih =>
    obtain ⟨a,n⟩ := a
    simp only [List.cons_append,jet,ih]
    apply eqJ <;> simp only [add] <;> grind

theorem jet_times (a n : Int) (p : Poly) : jet (times a n p) = mul (atom a n) (jet p) := by
  induction p with
  | nil => apply eqJ <;> simp [times,jet,zero,mul] <;> grind
  | cons v t ih =>
    obtain ⟨b,m⟩ := v
    rw [times,jet,ih,jet]
    apply eqJ <;> simp only [atom,add,mul] <;> grind

theorem jet_product (p q : Poly) : jet (product p q) = mul (jet p) (jet q) := by
  induction p with
  | nil => apply eqJ <;> simp [product,jet,zero,mul] <;> grind
  | cons v p ih =>
    obtain ⟨a,n⟩ := v
    rw [product,jet_add,jet_times,ih,jet]
    apply eqJ <;> simp only [add,mul] <;> grind

theorem weight_add (p q : Poly) (f : Int → Int) :
    weight (p++q) f = weight p f + weight q f := by
  induction p with
  | nil => simp [weight]
  | cons v p ih =>
    obtain ⟨a,n⟩ := v
    simp [weight,ih,Int.add_assoc]

theorem weight_times (a n : Int) (p : Poly) (f : Int → Int) :
    weight (times a n p) f = a * weight p (fun k => f (n+k)) := by
  induction p with
  | nil => simp [times,weight]
  | cons v p ih =>
    obtain ⟨b,m⟩ := v
    simp only [times,weight,ih]
    grind

theorem weight_product (p q : Poly) (f : Int → Int) :
    weight (product p q) f = weight p (fun n => weight q (fun k => f (n+k))) := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,n⟩ := v
    rw [product,weight_add,weight_times,ih,weight]

end Laurent

end Jones.Arborescent.Raw
