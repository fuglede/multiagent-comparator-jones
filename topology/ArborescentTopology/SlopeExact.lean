import ArborescentTopology.SlopeRails

/-!
# Exact transverse coordinates along unit-speed straight segments
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

open Bracket.Model.Ribbon

namespace Collar

variable {x y : ℝ} {F : Angle × ℝ → Plane} {g : Angle → ℝ}

open Twists Screen.Bracket

variable {A : Frame} {n : ℕ} {u : Visit n → ℝ} {t : Fin n → Bool}
    {w : Space} {a d : ℝ}

open scoped NNReal

variable {f L : Angle → ℝ} {z : Angle} {δ : ℝ} {K : ℝ≥0} {c : Angle → Plane}

theorem affine_rise {d : ℝ} (h : ∀ᶠ y in 𝓝 x, f (phase y) = d+y) :
    Rise f (phase x) := by
  refine ⟨1,one_pos,?_⟩
  have t := ((continuous_fst (X:=ℝ) (Y:=ℝ)).add continuous_snd).tendsto (x,0)
  simp only [Pi.add_apply,add_zero] at t
  have k := (phase_quotient.isOpenMap.prodMap (IsOpenMap.id (X:=ℝ))).image_mem_nhds
    (((continuous_fst.tendsto (x,(0:ℝ))).eventually h).and (t.eventually h))
  filter_upwards [k] with p g _
  obtain ⟨⟨y,s⟩,⟨a,b⟩,rfl⟩ := g
  change 1*s ≤ f (phase (y+s)) - f (phase y)
  simp only [Pi.add_apply] at a b
  rw [b,a]
  linarith

theorem affine_weight {d : ℝ} (h : ∀ᶠ y in 𝓝 x, f (phase y) = d+y) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 x, weight δ f (phase y) = 1 := by
  filter_upwards [(affine_rise h).on] with δ k
  exact (phase_quotient.continuous.tendsto x).eventually k

theorem constant_weight {d : ℝ} (p : ∀ᶠ y in 𝓝 x, f (phase y) = d) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 x, weight δ f (phase y) = 0 := by
  have m := (continuous_const.add continuous_id : Continuous (fun t : ℝ => x+t)).tendsto 0
  simp only [Pi.add_apply,add_zero] at m
  have h : ∀ᶠ y in 𝓝[>] (0:ℝ), f (phase x + phase y) = f (phase x) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [m.eventually p] with y k
    exact k.trans p.self_of_nhds.symm
  have l : ¬ Rise f (phase x) := by
    intro q
    obtain ⟨y,a,b⟩ := (q.pos.and h).exists
    exact a.ne b.symm
  have b : ¬ Rise (-f) (phase x) := by
    intro q
    obtain ⟨y,a,b⟩ := (q.pos.and h).exists
    exact a.ne (congrArg Neg.neg b.symm)
  filter_upwards [self_mem_nhdsWithin] with δ v
  exact (phase_quotient.continuous.tendsto x).eventually (weight_off v l b)

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
