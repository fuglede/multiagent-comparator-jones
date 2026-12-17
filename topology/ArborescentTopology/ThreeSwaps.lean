import ArborescentTopology.ThreePins

/-!
# The double interchange and the two half twists on three strands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {N : Type} {f g : I → N → Plane} {w : N → ℝ}

theorem Priority.stack (u : Priority w f) (v : Priority w g) (e : f 1 = g 0) :
    Priority w (Weave.stack f g) := by
  intro t
  obtain ⟨i,t,rfl⟩ := scale_onto t
  rw [stack_scale e]
  cases i
  · exact u t
  exact v t

theorem Moving.reorder (a : Moving f) (p : Equiv.Perm N) : Moving (Weave.reorder p f) :=
  fun i => a (p i)

def shift (b : Bool) := swap (!b) * swap b

def twice (b : Bool) := stack (crossAt b) (reorder (swap b) (crossAt (!b)))

def thrice (b : Bool) := stack (twice b) (reorder (shift b) (crossAt b))

theorem second_match (b : Bool) :
    crossAt b 1 = reorder (swap b) (crossAt (!b)) 0 := by
  rw [cross_end,reorder,cross_start]

theorem twice_start (b : Bool) : twice b 0 = rest :=
  (stack_zero (second_match b)).trans (cross_start b)

theorem twice_end (b : Bool) : twice b 1 = rest ∘ shift b := by
  rw [twice,stack_one (second_match b),reorder,cross_end]
  rfl

theorem twice_open (b : Bool) :
    openBraid (twice b) = SumBall.join (generator b) (generator (!b)) := by
  rw [twice,stack_open (second_match b),reorder_open]
  rfl

theorem twice_moving (b : Bool) : Moving (twice b) :=
  (cross_moving b).stack ((cross_moving _).reorder _) (second_match b)

theorem aligned_second (b : Bool) : Aligned (!b) (swap b) := by
  rintro (_|_|_) (_|_|_) <;> cases b <;>
    norm_num [swap,place,Ordered,Equiv.swap_apply_of_ne_of_ne]

theorem twice_priority (b : Bool) : Priority place (twice b) :=
  (cross_priority b).stack (swap_priority (aligned_second b)) (second_match b)

theorem third_match (b : Bool) : twice b 1 = reorder (shift b) (crossAt b) 0 := by
  rw [twice_end,reorder,cross_start]

def reversePins := Equiv.swap Pin.low Pin.high

theorem third_perm (b : Bool) : swap b * shift b = reversePins := by
  cases b <;> ext i <;> cases i <;> rfl

theorem thrice_start (b : Bool) : thrice b 0 = rest :=
  (stack_zero (third_match b)).trans (twice_start b)

theorem thrice_end (b : Bool) : thrice b 1 = rest ∘ reversePins := by
  rw [thrice,stack_one (third_match b),reorder,cross_end,← third_perm b]
  rfl

theorem thrice_open (b : Bool) :
    openBraid (thrice b) = SumBall.join
      (SumBall.join (generator b) (generator (!b))) (generator b) := by
  rw [thrice,stack_open (third_match b),twice_open,reorder_open]
  rfl

theorem thrice_moving (b : Bool) : Moving (thrice b) :=
  (twice_moving b).stack ((cross_moving _).reorder _) (third_match b)

theorem aligned_third (b : Bool) : Aligned b (shift b) := by
  rintro (_|_|_) (_|_|_) <;> cases b <;>
    norm_num [shift,Equiv.Perm.mul_apply,swap,place,Ordered,Equiv.swap_apply_of_ne_of_ne]

theorem thrice_priority (b : Bool) : Priority place (thrice b) :=
  (twice_priority b).stack (swap_priority (aligned_third b)) (third_match b)

theorem third_move : Ball.Relative
    (SumBall.join (SumBall.join (generator false) (generator true)) (generator false))
    (SumBall.join (SumBall.join (generator true) (generator false)) (generator true)) := by
  have a : Guided (thrice false) (thrice true) := by
    refine guided place_inj (thrice_moving _) (thrice_moving _)
      (thrice_priority _) (thrice_priority _) ?_ ?_
    · rw [thrice_start,thrice_start]
      exact SameOrder.refl rest_inj
    rw [thrice_end,thrice_end]
    exact SameOrder.refl (rest_inj.comp reversePins.injective)
  have k := (a.fixed ((thrice_start _).trans (thrice_start _).symm)
    ((thrice_end _).trans (thrice_end _).symm) (by intro i;rw [thrice_start];rfl)
    (by intro i;rw [thrice_end];rfl)).strands
  change Ball.Relative (openBraid (thrice false)) (openBraid (thrice true)) at k
  rw [thrice_open,thrice_open] at k
  exact k

end Jones.Arborescent.Pillow.Geometry.Weave
