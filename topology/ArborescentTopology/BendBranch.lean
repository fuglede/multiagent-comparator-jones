import ArborescentTopology.BendOutside

/-!
# Parametrize the two halves of each visit interval
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

def branch (z : α → Angle) (k : α × Bool) := point (z k.1) k.2

theorem signed_abs (b) (h : 0 ≤ u) : |sign b * u| = u := by
  cases b <;> simp [sign,abs_of_nonneg h]

theorem sides (u : ℝ) : ∃ b, sign b * |u| = u := by
  rcases le_total 0 u with h|h
  · exact ⟨true,by simp [sign,abs_of_nonneg h]⟩
  exact ⟨false,by simp [sign,abs_of_nonpos h]⟩

theorem cover (z : α → Angle) (d) (a : Angle) :
    a ∈ outside z d ∨ ∃ k u, u ∈ Icc 0 d ∧ branch z k u = a := by
  by_cases k : a ∈ outside z d
  · exact .inl k
  simp only [outside,mem_ofPred_eq,not_forall,not_ne_iff] at k
  obtain ⟨i,u,l,rfl⟩ := k
  obtain ⟨b,h⟩ := sides u
  exact .inr ⟨(i,b),_,⟨abs_nonneg _,l.le⟩,by simp [branch,ExitOrder.point,h]⟩

variable {k l : α × Bool}

theorem branch_end (h : u ∈ Icc 0 d) (p : branch z k u ∈ outside z d) : u = d := by
  apply h.2.eq_or_lt.resolve_right
  exact fun v => p k.1 _ (by rw [signed_abs _ h.1];exact v) (show
    z k.1 + phase (sign k.2*u) = branch z k u from rfl)

theorem Windows.identify (w : Windows z m d) (h : u ∈ Icc 0 d) (g : v ∈ Icc 0 d)
    (e : branch z k u = branch z l v) : u = v ∧ k.1 = l.1 ∧ (u = 0 ∨ k = l) := by
  obtain ⟨a,y⟩ := w.unique (u:=sign k.2*u) (v:=sign l.2*v)
    (by rw [signed_abs _ h.1];exact h.2) (by rw [signed_abs _ g.1];exact g.2) e
  have q := congrArg abs y
  rw [signed_abs _ h.1,signed_abs _ g.1] at q
  refine ⟨q,a,or_iff_not_imp_left.mpr fun t => Prod.ext a ?_⟩
  subst v
  have j := mul_right_cancel₀ t y
  cases h₁ : k.2 <;> cases h₂ : l.2 <;> first | rfl | norm_num [sign,h₁,h₂] at j

theorem Windows.only_center (w : Windows z m d) (h : u ∈ Icc 0 d) {j}
    (e : branch z k u = m j) : u = 0 := by
  have a : sign k.2*u = 0 := w.mark (by rw [signed_abs _ h.1];exact h.2) e
  rw [← signed_abs k.2 h.1,a,abs_zero]

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
