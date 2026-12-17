import ArborescentTopology.SlopeSets

/-!
# Lipschitz weights supported on the increasing coordinate charts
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

def ramp (δ : ℝ) (f : Angle → ℝ) (z : Angle) :=
  min (max ((margin f z - δ)/δ) 0) 1

def weight (δ : ℝ) (f : Angle → ℝ) (z : Angle) := ramp δ f z - ramp δ (-f) z

theorem ramp_bound (f : Angle → ℝ) (δ : ℝ) :
    LipschitzWith ‖δ⁻¹‖₊ (ramp δ f) := by
  refine LipschitzWith.min_const (LipschitzWith.max_const ?_ _) _
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro z y
  have b := (margin_bound f).dist_le_mul z y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at b
  rw [Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,div_eq_mul_inv,abs_mul,
    coe_nnNorm,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left b (abs_nonneg _)

theorem weight_bound (f : Angle → ℝ) (δ : ℝ) :
    LipschitzWith (‖δ⁻¹‖₊ + ‖δ⁻¹‖₊) (weight δ f) :=
  (ramp_bound f δ).sub (ramp_bound (-f) δ)

theorem ramp_nonneg (δ : ℝ) (f : Angle → ℝ) (z : Angle) : 0 ≤ ramp δ f z :=
  le_min (le_max_right _ _) zero_le_one

theorem ramp_off (k : 0 < δ) (u : ¬ Rise f z) :
    ∀ᶠ y in 𝓝 z, ramp δ f y = 0 := by
  have v := lt_of_le_of_lt (not_lt.mp (mt margin_pos.mp u)) k
  filter_upwards [((margin_bound f).continuous.tendsto z).eventually (gt_mem_nhds v)] with y h
  have l := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt h)) k.le
  rw [ramp,max_eq_right l,min_eq_left zero_le_one]

theorem Rise.on (h : Rise f z) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 z, weight δ f y = 1 := by
  have k := half_pos (margin_pos.mpr h)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds k)] with δ u v
  have d : 0 < δ := u
  have a : 2*δ < margin f z := by change δ < _ at v; linarith
  filter_upwards [ramp_off d h.opposite,
    ((margin_bound f).continuous.tendsto z).eventually (lt_mem_nhds a)] with y w b
  have m : 1 ≤ (margin f y - δ)/δ := (le_div_iff₀ d).mpr (by change _ < margin f y at b; linarith)
  rw [weight,w,sub_zero,ramp,min_eq_right (le_trans m (le_max_left _ _))]

theorem weight_off (k : 0 < δ) (h : ¬ Rise f z) (v : ¬ Rise (-f) z) :
    ∀ᶠ y in 𝓝 z, weight δ f y = 0 := by
  filter_upwards [ramp_off k h,ramp_off k v] with y l m
  rw [weight,l,m,sub_zero]

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
