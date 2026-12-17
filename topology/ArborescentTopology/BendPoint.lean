import ArborescentTopology.BendTurn

/-!
# Move a vanishing vector continuously while fixing the origin
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

variable {x y : Plane} {a b r : ℝ} {f g : I → Plane} {t : I}

structure Vanishes (f : I → Plane) : Prop where
  cont : Continuous f
  tip : f 1 = 0
  away : ∀ t, t ≠ 1 → f t ≠ 0

def length (f : I → Plane) := SumBall.norm ∘ f

theorem Vanishes.ends (c : Vanishes f) : length f 1 = 0 := by
  rw [length,Function.comp_apply,c.tip,radius_zero]

theorem Vanishes.agree (c : Vanishes f) (d : Vanishes g) (t) :
    Compatible (length f t) (length g t) := by
  by_cases k : t = 1
  · rw [k]
    exact .inl ⟨c.ends,d.ends⟩
  exact .inr ⟨norm_pos (c.away _ k),norm_pos (d.away _ k)⟩

def turn (f g : I → Plane) (t) := arg (g t) - arg (f t)

theorem Vanishes.turn_cont (c : Vanishes f) (d : Vanishes g) (t) (k : t ≠ 1) :
    ContinuousAt (turn f g) t :=
  ((arg_cont (d.away t k)).comp (f := g) d.cont.continuousAt).sub
    ((arg_cont (c.away t k)).comp (f := f) c.cont.continuousAt)

def pivot (c : Vanishes f) (d : Vanishes g) : Isotopy Plane :=
  (radial (radius_cont.comp c.cont) (radius_cont.comp d.cont) (c.agree d)).compose
    (rotation (radius_cont.comp c.cont) c.ends (c.turn_cont d))

theorem pivot_zero (c : Vanishes f) (d : Vanishes g) (t) :
    (pivot c d).atTime t 0 = 0 := by
  change resize (length f t) (length g t) (spin (length f) (turn f g) t 0) = 0
  rw [spin_zero,resize,radius_zero,size_zero (c.agree d t),origin]

theorem pivot_start (c : Vanishes f) (d : Vanishes g) (e : f 0 = g 0) (x) :
    (pivot c d).atTime 0 x = x := by
  change resize (SumBall.norm (f 0)) (SumBall.norm (g 0))
    (spin (length f) (turn f g) 0 x) = x
  rw [spin,stop,zero_mul,turn,e,sub_self,add_zero,polar,resize,
    size_same (SumBall.norm_nonneg _),polar]

theorem pivot_match (c : Vanishes f) (d : Vanishes g) (t) :
    (pivot c d).atTime t (f t) = g t := by
  by_cases k : t = 1
  · rw [k,c.tip,d.tip,pivot_zero]
  have u := norm_pos (c.away _ k)
  change resize (SumBall.norm (f t)) (SumBall.norm (g t))
    (spin (length f) (turn f g) t (f t)) = g t
  rw [spin,length,Function.comp_apply,stop_self t u,turn,add_sub_cancel,resize,
    ray_norm u,arg_ray u,size_eq,polar]

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
