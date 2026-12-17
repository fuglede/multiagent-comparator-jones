import ArborescentTopology.OrbitSlide

/-!
# Iterating the rotating braid through any positive number of blocks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

def pair := letter true * letter false

theorem pair_class : openClass (openBraid (twice true)) = pair := by
  rw [twice_open]
  rfl

structure Blocks (n : ℕ) (u : I → ℝ) (g : I → Pin → Plane) : Prop where
  cont : Continuous u
  start : u 0 = 0
  stop : u 1 = n
  first : g 0 = rest
  last : g 1 = rest ∘ (shift true ^ n)
  guide : Guided (timed u) g

def extendTime (u : I → ℝ) := stack (fun t => (t:ℝ)) (fun t => 1+u t)
def extendPath (g : I → Pin → Plane) := stack (twice true) (reorder (shift true) g)

variable {u : I → ℝ} {g : I → Pin → Plane} {n : ℕ}

namespace Blocks

theorem startBlock : Blocks 1 (fun t => t.val) (twice true) :=
  ⟨continuous_subtype_val,rfl,by simp,twice_start _,by rw [pow_one,twice_end],spin_guided⟩

variable (b : Blocks n u g)
include b

theorem matched : twice true 1 = reorder (shift true) g 0 := by
  rw [twice_end,reorder,b.first]

theorem times : spin 1 = reorder (shift true) (timed u) 0 := by
  rw [spin_step,reorder,timed,b.start]
  rfl

theorem splice_time : timed (extendTime u) = stack spin (reorder (shift true) (timed u)) := by
  have v : ((1:I):ℝ) = 1+u 0 := by rw [b.start,add_zero];rfl
  funext t
  obtain ⟨i,t,rfl⟩ := scale_onto t
  rw [timed,extendTime,stack_scale (f := fun t => t.val) (g := fun t => 1+u t) v,stack_scale b.times]
  cases i
  · rfl
  exact orbit_step _

theorem add : Blocks (n+1) (extendTime u) (extendPath g) := by
  let f (t : I) := (t:ℝ)
  let h (t : I) := 1+u t
  have v : f 1 = h 0 := by simp [f,h,b.start]
  refine ⟨stack_cont v id continuous_subtype_val (continuous_const.add b.cont),
    stack_zero v,?_,(stack_zero b.matched).trans (twice_start _),?_,?_⟩
  · change stack f h 1 = _
    rw [stack_one v]
    unfold h
    rw [b.stop]
    push_cast
    ring
  · rw [extendPath,stack_one b.matched,reorder,b.last,pow_succ]
    rfl
  rw [b.splice_time]
  exact spin_guided.stack (b.guide.reorder _) b.times b.matched

theorem open_mul :
    openClass (openBraid (extendPath g)) = pair * openClass (openBraid g) := by
  rw [extendPath,stack_open b.matched,reorder_open,class_join,pair_class]

theorem close_mul :
    linkClass (closedBraid (extendPath g)) = sew pair (openClass (openBraid g)) := by
  rw [extendPath,stack_closed b.matched,reorder_open,class_close,pair_class]

end Blocks

end Jones.Arborescent.Pillow.Geometry.Weave
