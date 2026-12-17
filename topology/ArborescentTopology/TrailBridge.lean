import ArborescentTopology.TrailScale

/-!
# A simple piecewise linear arc with compatible directions at both ends
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

structure Bridge (U : Set Plane) (x y v w : Plane) (a b : ℝ) (f : ℝ → Plane) : Prop where
  cont : Continuous f
  simple : InjOn f (Icc a b)
  inside : MapsTo f (Ioo a b) U
  start : f a = x
  finish : f b = y
  first : ∃ u, After f a u ∧ Common v u
  last : ∃ u, Before f b u ∧ Common w u
  corners : ∀ t ∈ Ioo a b, Corner f t

theorem Passage.bridge (p : Passage U x y v w) (k : a < b) (e : x ≠ y) :
    ∃ f, Bridge U x y v w a b f := by
  obtain ⟨f,l,c,u,g⟩ := p.cross
  have n : 0 < l := c.length.lt_of_ne (by rintro rfl;exact e (u.symm.trans g))
  let s := l/(b-a)
  have d : 0 < s := div_pos n (sub_pos.mpr k)
  have m : StrictMono (warp a s) :=
    fun _ _ i => mul_lt_mul_of_pos_left (sub_lt_sub_right i _) d
  have j : warp a s a = 0 := by simp [warp]
  have z : warp a s b = l := div_mul_cancel₀ _ (sub_pos.mpr k).ne'
  have r : MapsTo (warp a s) (Ioo a b) (Ioo 0 l) := by
    intro t h
    exact ⟨j.symm.trans_lt (m h.1),(m h.2).trans_eq z⟩
  refine ⟨f ∘ warp a s,c.cont.comp (by unfold warp;fun_prop),?_,c.inside.comp r,
    by rw [Function.comp_apply,j,u],by rw [Function.comp_apply,z,g],?_,?_,
    fun _ t => (c.corner (r t)).change d⟩
  · have h : MapsTo (warp a s) (Icc a b) (Icc 0 l) := by
      intro t h
      exact ⟨j.symm.trans_le (m.monotone h.1),(m.monotone h.2).trans_eq z⟩
    exact c.simple.comp m.injective.injOn h
  · obtain ⟨q,_,_,t⟩ := c.right 0 ⟨le_rfl,n⟩
    have h := Common.of_dot (p.start.direction c n u t)
    exact ⟨_,After.change (by rw [j];exact t) d,h.scale d⟩
  obtain ⟨q,_,_,t⟩ := c.left l ⟨n,le_rfl⟩
  have h := Common.of_dot (p.finish.approach c n g t)
  exact ⟨_,Before.change (by rw [z];exact t) d,h.scale d⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
