import ArborescentTopology.FiniteAlexander

/-!
# A splitting of a rational exact sequence
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C]

theorem split_exact (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C)
    (l : Function.Injective f) (t : LinearMap.range f = LinearMap.ker g)
    (r : Function.Surjective g) :
    ∃ e : (A × C) ≃ₗ[ℚ] B, (∀ a, e (a,0) = f a) ∧ ∀ z, g (e z) = z.2 := by
  obtain ⟨s,w⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr r)
  have m (a : A) : g (f a) = 0 := LinearMap.mem_ker.mp (by
    rw [← t]; exact LinearMap.mem_range.mpr ⟨a,rfl⟩)
  have u (c : C) : g (s c) = c := DFunLike.congr_fun w c
  have v (z : A × C) : g ((f.coprod s) z) = z.2 := by
    rw [LinearMap.coprod_apply,map_add,m,u,zero_add]
  have k : Function.Injective (f.coprod s) := by
    intro x y e
    have d := (v x).symm.trans ((congrArg g e).trans (v y))
    rw [LinearMap.coprod_apply,LinearMap.coprod_apply,d] at e
    exact Prod.ext (l (add_right_cancel e)) d
  have j : Function.Surjective (f.coprod s) := by
    intro b
    have d : b - s (g b) ∈ LinearMap.range f := by
      rw [t,LinearMap.mem_ker,map_sub,u,sub_self]
    obtain ⟨a,e⟩ := LinearMap.mem_range.mp d
    exact ⟨(a,g b),by change f a + s (g b) = b;rw [e,sub_add_cancel]⟩
  refine ⟨LinearEquiv.ofBijective _ ⟨k,j⟩,fun a => ?_,v⟩
  change f a + s 0 = f a
  rw [map_zero,add_zero]

end Jones.Arborescent.Pillow.Geometry.Alexander
