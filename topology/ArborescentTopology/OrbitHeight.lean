import ArborescentTopology.TorusBraid

/-!
# Reading off the crossing order in one third of a turn
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

theorem ray_point {s : ℝ} (l : 0 ≤ s) (h : s ≤ 1) :
    point (phase s) = (1 - |2*s-1|,2*s-1) := by
  rcases le_total (2*s) 1 with a|a
  · let r : I := ⟨2*s,by constructor <;> linarith⟩
    have e : phase s = theta true false r := by
      change phase s = phase (2*s/2)
      congr 1
      ring
    rw [point,e,rim_apply,abs_of_nonpos (by linarith : 2*s-1 ≤ 0)]
    simp [meridian,sign,bit,r]
  let r : I := ⟨2*(1-s),by constructor <;> linarith⟩
  have e : phase s = theta true true r := by
    change phase s = phase (1-2*(1-s)/2)
    congr 1
    ring
  rw [point,e,rim_apply,abs_of_nonneg (by linarith : 0 ≤ 2*s-1)]
  simp [meridian,sign,bit,r]
  constructor <;> ring

theorem point_neg (s : ℝ) :
    point (phase (-s)) = (-(point (phase s)).1,(point (phase s)).2) := by
  rw [point,point,show phase (-s) = -phase s from rfl,rim_neg]
  simp [reverseDisk,neg_div]

theorem point_opposite (s : ℝ) :
    point (phase (s+1)) = (-(point (phase s)).1,-(point (phase s)).2) := by
  rw [point,point,show phase (s+1) = phase s + phase 1 from rfl,Comparison.rim_opposite]
  simp [Charts.oppositeDisk,neg_div]

open Pin

theorem low_point (t : I) :
    spin t low = (|4*(1-(t:ℝ))/3-1|-1,4*(1-(t:ℝ))/3-1) := by
  let s := 2*(1-(t:ℝ))/3
  have l : 0 ≤ s := by unfold s;linarith [t.prop.2]
  have h : s ≤ 1 := by unfold s;linarith [t.prop.1]
  rw [spin,orbit,ray,place,show 2*((t:ℝ)+ -1)/3 = -s by unfold s;ring,
    point_neg,ray_point l h,show 2*s = 4*(1-(t:ℝ))/3 by unfold s;ring]
  exact Prod.ext (by dsimp only;ring) rfl

theorem mid_point (t : I) : spin t centerPin = (1-|4*(t:ℝ)/3-1|,4*(t:ℝ)/3-1) := by
  rw [spin,orbit,ray,place,add_zero,ray_point (by linarith [t.prop.1]) (by linarith [t.prop.2]),
    show 2*(2*(t:ℝ)/3) = 4*(t:ℝ)/3 by ring]

theorem high_point (t : I) :
    spin t high = (2-4*((t:ℝ)+1)/3,1-|2-4*((t:ℝ)+1)/3|) := by
  let x := 2*((t:ℝ)+1)/3
  rw [spin,orbit,ray,place]
  change point (phase x) = _
  rcases le_total x 1 with h|h
  · have l : 0 ≤ x := by unfold x;linarith [t.prop.1]
    rw [ray_point l h,abs_of_nonneg (show 0 ≤ 2*x-1 by unfold x;linarith [t.prop.1]),
      abs_of_nonneg (show 0 ≤ 2-4*((t:ℝ)+1)/3 by unfold x at h;linarith)]
    unfold x
    exact Prod.ext (by dsimp only;ring) (by dsimp only;ring)
  have k := point_opposite (x-1)
  have g : x-1 ≤ 1 := by unfold x;linarith [t.prop.2]
  rw [sub_add_cancel,ray_point (by linarith) g,abs_of_nonpos
    (show 2*(x-1)-1 ≤ 0 by unfold x;linarith [t.prop.2])] at k
  rw [k,abs_of_nonpos (show 2-4*((t:ℝ)+1)/3 ≤ 0 by unfold x at h;linarith)]
  unfold x
  exact Prod.ext (by dsimp only;ring) (by dsimp only;ring)

end Jones.Arborescent.Pillow.Geometry.Weave
