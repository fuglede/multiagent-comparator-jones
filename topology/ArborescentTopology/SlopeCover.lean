import ArborescentTopology.SlopePerturb

/-!
# A uniformly nonvanishing field on a curve with local coordinate speed bounds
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

def Fast (f : Angle → ℝ) (z : Angle) := Rise f z ∨ Rise (-f) z

def Moving (c : Angle → Plane) := ∀ z, Fast (Prod.fst ∘ c) z ∨ Fast (Prod.snd ∘ c) z

def heading (δ : ℝ) (c : Angle → Plane) (z : Angle) : Plane :=
  (weight δ (Prod.fst ∘ c) z, weight δ (Prod.snd ∘ c) z)

theorem Rise.near (h : Rise f z) :
    ∀ᶠ p : Angle × ℝ in 𝓝 (z,0), 0 < p.2 → weight p.2 f p.1 = 1 := by
  have t := (margin_bound f).continuous.comp
    (continuous_fst (Y:=ℝ))
  have a : Continuous (fun p : Angle × ℝ => 2 * p.2) := by fun_prop
  have b : 2 * (0:ℝ) < margin f z := by simpa using margin_pos.mpr h
  filter_upwards [Filter.Tendsto.eventually_lt (a.tendsto (z,0)) (t.tendsto (z,0)) b,
    (continuous_fst.tendsto (z,(0:ℝ))).eventually ((rise_open f).eventually_mem h)]
    with p k g d
  have l := (ramp_off d (show Rise f p.1 from g).opposite).self_of_nhds
  have m : 1 ≤ (margin f p.1 - p.2)/p.2 :=
    (le_div_iff₀ d).mpr (by change 2*p.2 < margin f p.1 at k; linarith)
  rw [weight,l,sub_zero,ramp,min_eq_right (le_trans m (le_max_left _ _))]

theorem Fast.near (h : Fast f z) :
    ∀ᶠ p : Angle × ℝ in 𝓝 (z,0), 0 < p.2 → weight p.2 f p.1 ≠ 0 := by
  rcases h with l|l
  · filter_upwards [l.near] with p g k
    rw [g k]
    exact one_ne_zero
  filter_upwards [l.near] with p g k
  have u := g k
  rw [weight,neg_neg] at u
  rw [weight,← neg_sub,u]
  exact neg_ne_zero.mpr one_ne_zero

theorem Moving.field (p : Moving c) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z, (heading δ c z).1 ≠ 0 ∨ (heading δ c z).2 ≠ 0 := by
  suffices ∀ᶠ δ in 𝓝 (0:ℝ), ∀ z, 0 < δ →
      (heading δ c z).1 ≠ 0 ∨ (heading δ c z).2 ≠ 0 by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds this]
      with δ k h z
    exact h z k
  apply uniform_test
  intro z
  rcases p z with l|l
  · filter_upwards [l.near] with v h k
    exact Or.inl (h k)
  filter_upwards [l.near] with v h k
  exact Or.inr (h k)

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
