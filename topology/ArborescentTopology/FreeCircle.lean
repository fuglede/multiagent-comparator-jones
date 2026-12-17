import ArborescentTopology.FreeTies

/-!
# Choosing an interval cut away from all identifications
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {ι : Type}

variable {α : Type}

variable {X : Type} [TopologicalSpace X] {l r : α → X}

theorem first_point [Finite α] (e : Angle ≃ₜ X) (l r : α → X) :
    ∃ a : Angle ≃ₜ X, (∀ i, a (lap 0) ≠ l i) ∧ ∀ i, a (lap 0) ≠ r i := by
  let k := (AddCircle.equivIco (2:ℝ) 0).symm.trans e.toEquiv
  have := (Set.Ico_infinite (show (0:ℝ) < 0+2 by norm_num)).to_subtype
  have := Infinite.of_injective k k.injective
  obtain ⟨x,_,m⟩ := Set.infinite_univ.exists_notMem_finite
    ((Set.finite_range l).union (Set.finite_range r))
  let a := (Homeomorph.addLeft (e.symm x - lap 0)).trans e
  have p : a (lap 0) = x := (congrArg e (sub_add_cancel _ _)).trans (e.apply_symm_apply x)
  exact ⟨a,fun i h => m (.inl ⟨i,h.symm.trans p⟩),fun i h => m (.inr ⟨i,h.symm.trans p⟩)⟩

omit [TopologicalSpace X] in
theorem option_injective {L : Option α → I} (u : I → X) (a : Function.Injective l)
    (b : ∀ i, u (L (some i)) = l i) (d : ∀ i, u (L none) ≠ l i) :
    Function.Injective L := by
  rintro (_|i) (_|j) h
  · rfl
  · exact (d j ((congrArg u h).trans (b j))).elim
  · exact (d i ((congrArg u h.symm).trans (b i))).elim
  exact congrArg some (a ((b _).symm.trans ((congrArg u h).trans (b _))))

theorem free_circle [Finite α] (a : Angle ≃ₜ X) {f : X → Boundary} (c : Continuous f)
    (i : Function.Injective l) (j : Function.Injective r) (s : ∀ i j, l i ≠ r j)
    (b : ∀ i, f (l i) = f (r i)) (d : ∀ x y, f x = f y → x = y ∨
      ∃ i, (x = l i ∧ y = r i) ∨ (x = r i ∧ y = l i)) :
    ∃ T : Ties (Set.range f) (Option α), T.Free := by
  obtain ⟨e,h,k⟩ := first_point a l r
  obtain ⟨T,_,z,w,v,u⟩ := circle_marks e c b d
  have y (i) : e (lap 1) ≠ r i := by rw [← lap_ends];exact k _
  have g : e (lap 0) = e (lap 1) := congrArg e lap_ends
  refine ⟨T,option_injective (e ∘ lap) i v (by rw [z];exact h),
    option_injective (e ∘ lap) j u (by rw [w];exact y),?_⟩
  rintro (_|i) (_|j) t
  · rw [z,w] at t
    exact zero_ne_one t
  · rw [z] at t
    exact k j ((congrArg (e ∘ lap) t).trans (u j))
  · rw [w] at t
    exact h i (g.trans ((congrArg (e ∘ lap) t.symm).trans (v i)))
  exact s i j ((v i).symm.trans ((congrArg (e ∘ lap) t).trans (u j)))

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
