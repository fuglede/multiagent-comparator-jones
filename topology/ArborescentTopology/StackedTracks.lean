import ArborescentTopology.StrandPriority

/-!
# Concatenating labelled blocks and their intermediate heights
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {X N : Type}

def halfScale (z : Bool × I) := SumBall.scale z.1 z.2

theorem halfScale_q : IsQuotientMap halfScale := by
  apply IsQuotientMap.of_surjective_continuous
  · intro s
    obtain ⟨i,t,rfl⟩ := scale_onto s
    exact ⟨(i,t),rfl⟩
  exact continuous_prod_of_discrete_left.mpr scale_continuous

def stack (f g : I → X) (s : I) :=
  let z := Function.surjInv halfScale_q.surjective s
  (if z.1 then g else f) z.2

variable {f g : I → X}

theorem stack_scale (e : f 1 = g 0) (i : Bool) (t : I) :
    stack f g (SumBall.scale i t) = (if i then g else f) t := by
  suffices v : ∀ z : Bool × I, halfScale z = SumBall.scale i t →
      (if z.1 then g else f) z.2 = (if i then g else f) t from
    v _ (Function.rightInverse_surjInv halfScale_q.surjective _)
  rintro ⟨j,s⟩ (k : SumBall.scale j s = SumBall.scale i t)
  cases i <;> cases j <;> simp only [ite_true,ite_false,Bool.false_eq_true]
  · rw [scale_inj _ k]
  · obtain ⟨rfl,rfl⟩ := (scale_meet ..).mp k.symm
    exact e.symm
  · obtain ⟨rfl,rfl⟩ := (scale_meet ..).mp k
    exact e
  rw [scale_inj _ k]

theorem stack_zero (e : f 1 = g 0) : stack f g 0 = f 0 := by
  simpa [SumBall.scale,bit] using stack_scale e false 0

theorem stack_one (e : f 1 = g 0) : stack f g 1 = g 1 := by
  have v : SumBall.scale true 1 = 1 := Subtype.ext (by norm_num [SumBall.scale,bit])
  simpa only [v,ite_true] using stack_scale e true 1

theorem stack_cont {Y : Type} [TopologicalSpace Y] (e : f 1 = g 0) (k : X → Y)
    (a : Continuous fun t => k (f t)) (b : Continuous fun t => k (g t)) :
    Continuous fun t => k (stack f g t) := by
  apply halfScale_q.continuous_iff.mpr
  apply continuous_prod_of_discrete_left.mpr
  intro i
  simp only [Function.comp_def,halfScale,stack_scale e]
  cases i
  · exact a
  exact b

variable {a b c d : I → N → Plane}

theorem Moving.stack (k : Moving a) (l : Moving b) (e : a 1 = b 0) :
    Moving (Weave.stack a b) := fun i => stack_cont e (fun x => x i) (k i) (l i)

theorem stack_over {h j : I → N → ℝ} (u : Over a h) (v : Over b j)
    (e : a 1 = b 0) (r : h 1 = j 0) : Over (stack a b) (stack h j) := by
  intro t
  obtain ⟨i,t,rfl⟩ := scale_onto t
  rw [stack_scale e,stack_scale r]
  cases i
  · exact u t
  exact v t

theorem Guided.stack (k : Guided a b) (l : Guided c d) (e : a 1 = c 0) (v : b 1 = d 0) :
    Guided (Weave.stack a c) (Weave.stack b d) := by
  obtain ⟨h,p⟩ := k
  obtain ⟨j,q⟩ := l
  have r := p.one.trans q.zero.symm
  refine ⟨Weave.stack h j,p.left.stack q.left e,p.right.stack q.right v,
    fun i => stack_cont r (fun x => x i) (p.cont i) (q.cont i),
    stack_over p.over q.over e r,stack_over p.final q.final v r,?_,
    (stack_zero r).trans p.zero,(stack_one r).trans q.one⟩
  intro t
  obtain ⟨i,t,rfl⟩ := scale_onto t
  rw [stack_scale e,stack_scale v,stack_scale r]
  cases i
  · exact p.distinct t
  exact q.distinct t

end Jones.Arborescent.Pillow.Geometry.Weave
