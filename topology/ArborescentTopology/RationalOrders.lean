import ArborescentTopology.KnotsAtOne

/-!
# Orders at one for quotients of Laurent polynomials
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable {ι κ : Type}

variable {f g : ℝ → ℝ} {a b : ℤ → ℤ}

variable {u v w : ℝ → ℝ} {k r : ℕ}

/-- Clear a denominator that is nonzero at one. Values at its other
zeros have no effect on the order. -/
def Van (n : ℕ) (f : ℝ → ℝ) :=
  ∃ d : ℝ → ℝ, Laurent d ∧ d 1 ≠ 0 ∧ Order n (fun x => f x*d x)

theorem Order.van (p : Order n f) : Van n f :=
  ⟨_,Laurent.one,one_ne_zero,p.congr (by simp)⟩

theorem Van.order (p : Van n f) (h : Laurent f) : Order n f := by
  obtain ⟨d,l,v,z⟩ := p
  exact z.cancel h l v

theorem Van.zero (n : ℕ) : Van n (fun _ => 0) := (Order.zero _).van

theorem Van.mono (p : Van n f) (v : m ≤ n) : Van m f := by
  obtain ⟨d,l,u,z⟩ := p
  exact ⟨d,l,u,z.weaken v⟩

theorem Van.congr (p : Van n f) (q : ∀ x : ℝ, x ≠ 0 → g x = f x) : Van n g := by
  obtain ⟨d,l,v,z⟩ := p
  exact ⟨d,l,v,z.congr (fun _ t => congrArg (· * _) (q _ t))⟩

theorem Van.add (p : Van n f) (q : Van n g) : Van n (fun x => f x + g x) := by
  obtain ⟨_,l,v,z⟩ := p
  obtain ⟨_,h,t,s⟩ := q
  exact ⟨_,l.mul h,mul_ne_zero v t,((z.factor h).add (s.factor l)).congr (by intro _ _;ring)⟩

theorem Van.sub (p : Van n f) (q : Van n g) : Van n (fun x => f x - g x) := by
  obtain ⟨_,l,v,z⟩ := p
  obtain ⟨_,h,t,s⟩ := q
  exact ⟨_,l.mul h,mul_ne_zero v t,((z.factor h).sub (s.factor l)).congr (by intro _ _;ring)⟩

theorem Van.neg (p : Van n f) : Van n (fun x => -f x) :=
  ((Van.zero n).sub p).congr (by simp)

theorem Van.mul (p : Van n f) (q : Van m g) : Van (n+m) (fun x => f x * g x) := by
  obtain ⟨_,l,v,z⟩ := p
  obtain ⟨_,h,t,s⟩ := q
  exact ⟨_,l.mul h,mul_ne_zero v t,(z.mul s).congr (by intro _ _;ring)⟩

theorem Van.inv (p : Van 0 f) (t : f 1 ≠ 0) : Van 0 (fun x => (f x)⁻¹) := by
  obtain ⟨d,l,v,z⟩ := p
  have h := z.laurent
  refine ⟨_,h.mul h,mul_ne_zero (mul_ne_zero t v) (mul_ne_zero t v),
    (Order.start (l.mul h)).congr ?_⟩
  intro x _
  by_cases k : f x = 0
  · simp [k]
  field_simp

theorem Van.off (p : Van n f) (q : Van 0 u) (k : u 1 ≠ 0)
    (w : ∀ x : ℝ, x ≠ 0 → u x ≠ 0 → g x = f x) : Van n g := by
  obtain ⟨d,l,v,z⟩ := p
  obtain ⟨b,h,t,s⟩ := q
  refine ⟨_,l.mul s.laurent,mul_ne_zero v (mul_ne_zero k t),(z.factor s.laurent).congr ?_⟩
  intro x a
  by_cases m : u x = 0
  · simp [m]
  rw [w x a m,mul_assoc]

theorem Van.divisor (p : Van n (fun x => f x*g x)) (h : Van 0 g) (k : g 1 ≠ 0) :
    Van n f := by
  refine (p.mul (h.inv k)).off h k ?_
  exact fun _ _ v => by rw [mul_assoc,mul_inv_cancel₀ v,mul_one]

theorem Van.ratio (p : Laurent u) (q : Laurent v) (h : Laurent f) (l : Laurent g)
    (z : f 1 ≠ 0) (t : g 1 ≠ 0) :
    Van n (fun x => u x/f x - v x/g x) ↔ Ratio n u v f g := by
  have j := Order.start (h.mul l)
  have k := mul_ne_zero z t
  constructor
  · intro a
    refine ((a.mul j.van).off j.van k ?_).order ((p.mul l).sub (q.mul h))
    intro x _ v
    obtain ⟨b,c⟩ := mul_ne_zero_iff.mp v
    field_simp
  intro a
  refine Van.divisor (g := fun x => f x*g x) ((Order.van a).off j.van k ?_) j.van k
  intro x _ v
  obtain ⟨b,c⟩ := mul_ne_zero_iff.mp v
  field_simp

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
