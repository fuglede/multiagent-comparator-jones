import ArborescentTopology.TriangleGrowth

/-!
# A commutator with prescribed trace on complex pairs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Triangle

open Complex

def commutator (s t : Action) := (s*t)*(t*s)⁻¹

theorem commutes_on_points {s t : Action} {f g u : Pair → Pair}
    (i : ∀ x, s (pt x) = pt (f x)) (j : ∀ x, t (pt x) = pt (g x))
    (h : ∀ x, u (g (f x)) = f (g x)) (k : ∀ x, u (-x) = -u x) (z : Pair) :
    commutator s t (pt z) = pt (u z) := by
  obtain ⟨y,d⟩ := (t*s).surjective (pt z)
  induction y using Quotient.inductionOn with
  | _ y =>
    change (t*s) (pt y) = pt z at d
    rw [commutator,Equiv.Perm.mul_apply,← d,show (t*s)⁻¹ ((t*s) (pt y)) = pt y from (t*s).symm_apply_apply _]
    rw [Equiv.Perm.mul_apply,j,i,← h]
    rw [Equiv.Perm.mul_apply,i,j,same] at d
    rcases d with d|d
    · rw [d]
    rw [d,k]
    exact (same _ _).mpr (.inr rfl)

theorem infinite_commutator {s t : Action} {a d x y : ℂ} {A B C : ℝ} (p : a*d = 1)
    (l : a+d = A) (m : x+y = B) (n : x*a+y*d = -(C:ℂ))
    (h : 2 < discriminant A B C)
    (f : ∀ z, s (pt z) = pt (linear a 0 0 d z))
    (g : ∀ z, t (pt z) = pt (linear x 1 (x*y-1) y z))
    (k : ℕ) (u : 0 < k) : commutator s t ^ k ≠ 1 := by
  let i := x*y-a^2*(x*y-1)
  let j := x*(a^2-1)
  let v := y*(x*y-1)*(d^2-1)
  let w := x*y-d^2*(x*y-1)
  have e : i*w-j*v = 1 := by
    unfold i w j v
    linear_combination -(a*d+1)*(x*y-1)*p
  have r : i+w = (discriminant A B C : ℂ) := by
    unfold discriminant i w
    push_cast
    rw [← l,← m,show (C:ℂ) = -(x*a+y*d) by rw [n,neg_neg]]
    linear_combination (x^2+y^2-2)*p
  refine large_trace h e r (commutes_on_points f g ?_ (odd _ _ _ _)) k u
  intro z
  apply Prod.ext
  · simp only [i,j,linear]
    grind
  simp only [v,w,linear]
  grind

theorem infinite_actions {m n l : ℕ} (u : 2 ≤ m) (v : 2 ≤ n) (w : 2 ≤ l)
    (h : Hyperbolic m n l) :
    ∃ s t : Action, s ^ m = 1 ∧ t ^ n = 1 ∧ (t*s) ^ l = 1 ∧
      ∀ k : ℕ, 0 < k → commutator s t ^ k ≠ 1 := by
  obtain ⟨a,p,i⟩ := angled_root u
  obtain ⟨b,q,j⟩ := angled_root v
  obtain ⟨c,r,k⟩ := angled_root w
  obtain ⟨x,y,d,e⟩ := traces p.distinct (b+b⁻¹) (-(c+c⁻¹))
  let f := linear a 0 0 a⁻¹
  let g := linear x 1 (x*y-1) y
  let z := linear (-(x*a)) (-a⁻¹) (-((x*y-1)*a)) (-(y*a⁻¹))
  have A : Recurrence f (a+a⁻¹) := recurrence (by simp [mul_inv_cancel₀ p.ne]) rfl
  have B : Recurrence g (b+b⁻¹) := recurrence (by ring) d
  have R : Recurrence z (c+c⁻¹) := by
    refine recurrence ?_ (by rw [← neg_add,e,neg_neg])
    linear_combination mul_inv_cancel₀ p.ne
  obtain ⟨s,S⟩ := p.acts A (odd _ _ _ _)
  obtain ⟨t,T⟩ := q.acts B (odd _ _ _ _)
  have act (v) : (t*s) (pt v) = pt (z v) := by
    rw [Equiv.Perm.mul_apply,S,T]
    apply (same _ _).mpr
    right
    apply Prod.ext <;> simp [g,f,z,linear] <;> ring
  rw [j] at d
  rw [k] at e
  exact ⟨s,t,p.order A S,q.order B T,r.order R act,
    infinite_commutator (mul_inv_cancel₀ p.ne) i d e (hyperbolic_trace u v w h) S T⟩

end Jones.Arborescent.Pillow.Geometry.Triangle
