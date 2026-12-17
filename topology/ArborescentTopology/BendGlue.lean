import ArborescentTopology.BendBranch

/-!
# Glue continuous maps on the visit intervals and on their compact complement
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

variable [Finite α] {X : Type} [TopologicalSpace X] {f : Angle → X}
    {B : α × Bool → ℝ → X}

theorem Windows.glue (w : Windows z m d) (c : Continuous f) (p : ∀ i, Continuous (B i))
    (h : ∀ i b a, B (i,b) 0 = B (i,a) 0)
    (e : ∀ k, B k d = f (branch z k d)) :
    ∃ g : Angle → X, Continuous g ∧ EqOn g f (outside z d) ∧
      ∀ k u, u ∈ Icc 0 d → g (branch z k u) = B k u := by
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  let : CompactSpace (outside z d) := isCompact_iff_compactSpace.mp
    (outside_closed z d).isCompact
  let Y := (outside z d) ⊕ ((α × Bool) × Icc (0:ℝ) d)
  let a : Y → Angle := Sum.elim Subtype.val (fun y => branch z y.1 y.2.val)
  let b : Y → X := Sum.elim (fun t => f t.val) (fun y => B y.1 y.2.val)
  have l : Function.Surjective a := by
    intro x
    rcases cover z d x with k|⟨j,u,h,rfl⟩
    · exact ⟨.inl ⟨_,k⟩,rfl⟩
    exact ⟨.inr (j,⟨u,h⟩),rfl⟩
  have t : Continuous a :=
    continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_prod_of_discrete_left.mpr
      fun k => (point_cont (z k.1) k.2).comp continuous_subtype_val⟩
  have q : Continuous b :=
    continuous_sum_dom.mpr ⟨c.comp continuous_subtype_val,continuous_prod_of_discrete_left.mpr
      fun _ => (p _).comp continuous_subtype_val⟩
  have both (x : outside z d) (y : (α × Bool) × Icc (0:ℝ) d)
      (j : x.val = branch z y.1 y.2.val) : f x.val = B y.1 y.2.val := by
    have m := branch_end y.2.prop (show branch z y.1 y.2.val ∈ outside z d from j ▸ x.prop)
    rw [j,m,e]
  have v : ∀ i j, a i = a j → b i = b j := by
    rintro (x|⟨⟨i,u⟩,y⟩) (k|⟨⟨j,s⟩,l⟩) g
    · exact congrArg f g
    · exact both x _ g
    · exact (both k _ g.symm).symm
    change B (i,u) y.val = B (j,s) l.val
    obtain ⟨r,m,t⟩ := w.identify (k:=(i,u)) (l:=(j,s)) y.prop l.prop g
    rw [← r]
    rcases t with rfl'|t
    · change i = j at m
      rw [rfl',m,h _ u s]
    rw [t]
  obtain ⟨g,u,k⟩ := Graph.factor (IsQuotientMap.of_surjective_continuous l t) q v
  exact ⟨g,u,fun _ h => k (.inl ⟨_,h⟩),fun i _ r => k (.inr (i,⟨_,r⟩))⟩

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
