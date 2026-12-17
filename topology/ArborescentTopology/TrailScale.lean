import ArborescentTopology.TrailCorner

/-!
# Place diagonal germs on an arbitrary parameter interval by positive rescaling
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

def warp (a s : ℝ) (t : ℝ) := s * (t-a)

theorem stretch (s : ℝ) : Tendsto (fun h => s*h) (𝓝 (0:ℝ)) (𝓝 0) := by
  have h : Continuous (fun x : ℝ => s*x) := by fun_prop
  simpa using h.tendsto 0

theorem Before.change (h : Before f (warp a s t) v) (k : 0 < s) :
    Before (f ∘ warp a s) t (s • v) := by
  have j : Tendsto (fun r => s*r) (𝓝[<] (0:ℝ)) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(stretch s).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (p : r < 0)
    exact mul_neg_of_pos_of_neg k p
  filter_upwards [j.eventually h] with r e
  rw [Function.comp_apply,Function.comp_apply,show warp a s (t+r) = warp a s t+s*r
    by unfold warp;ring,e,smul_smul,mul_comm r]

theorem After.change (h : After f (warp a s t) v) (k : 0 < s) :
    After (f ∘ warp a s) t (s • v) := by
  have j : Tendsto (fun r => s*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(stretch s).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (p : 0 < r)
    exact mul_pos k p
  filter_upwards [j.eventually h] with r e
  rw [Function.comp_apply,Function.comp_apply,show warp a s (t+r) = warp a s t+s*r
    by unfold warp;ring,e,smul_smul,mul_comm r]

theorem Common.scale (h : Common v w) (k : 0 < s) : Common v (s • w) := by
  rcases h with j|j
  · left
    change 0 < v.1 * (s*w.1)
    rw [mul_left_comm];exact mul_pos k j
  right
  change 0 < v.2 * (s*w.2)
  rw [mul_left_comm];exact mul_pos k j

theorem Corner.change (h : Corner f (warp a s t)) (k : 0 < s) :
    Corner (f ∘ warp a s) t := by
  obtain ⟨v,w,c,d,p⟩ := h
  exact ⟨_,_,c.change k,d.change k,((p.symm.scale k).symm.scale k)⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
