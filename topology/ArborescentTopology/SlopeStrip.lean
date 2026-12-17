import ArborescentTopology.SlopeCover

/-!
# The dot product with the chosen direction separates nearby transverse fibers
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

def ribbon (δ : ℝ) (c : Angle → Plane) (p : Angle × ℝ) : Plane :=
  ((c p.1).1 + p.2 * (-(heading δ c p.1).2), (c p.1).2 + p.2 * (heading δ c p.1).1)

theorem ribbon_cont (δ : ℝ) (h : Continuous c) : Continuous (ribbon δ c) := by
  have b := (weight_bound (Prod.fst ∘ c) δ).continuous.comp
    (continuous_fst (Y:=ℝ))
  have a := (weight_bound (Prod.snd ∘ c) δ).continuous.comp
    (continuous_fst (Y:=ℝ))
  exact ((h.fst.comp continuous_fst).add (continuous_snd.mul a.neg)).prodMk
    ((h.snd.comp continuous_fst).add (continuous_snd.mul b))

def Nonzero (δ : ℝ) (c : Angle → Plane) :=
  ∀ z, (heading δ c z).1 ≠ 0 ∨ (heading δ c z).2 ≠ 0

theorem Nonzero.fiber (p : Nonzero δ c) (z : Angle) {u v : ℝ}
    (l : ribbon δ c (z,u) = ribbon δ c (z,v)) : u = v := by
  rcases p z with k|k
  · exact mul_right_cancel₀ k (add_left_cancel (congrArg Prod.snd l))
  exact mul_right_cancel₀ (neg_ne_zero.mpr k) (add_left_cancel (congrArg Prod.fst l))

theorem dot {x y a b r s : ℝ} (p : x ≠ 0 ∨ y ≠ 0) (h : x = 0 ∨ 0 < x*a)
    (k : y = 0 ∨ 0 < y*b) (e : a = r*(-y)-s*(-y)) (g : b = r*x-s*x) : False := by
  have u : 0 < x*a+y*b := by
    rcases h with l|l <;> rcases k with m|m
    · exact (p.elim (· l) (· m)).elim
    · simpa [l]
    · simpa [m]
    exact add_pos l m
  rw [e,g] at u
  linarith

theorem Nonzero.ahead (p : Nonzero δ c) (k : 0 < δ) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (0,0), ∀ z : Angle, 0 < v.1 → ∀ u : ℝ,
      ribbon δ c (z,u) ≠ ribbon δ c (z + phase v.1,v.2) := by
  apply uniform_test
  intro z
  filter_upwards [guided (Prod.fst ∘ c) z k (weight_bound (Prod.snd ∘ c) δ).neg,
    guided (Prod.snd ∘ c) z k (weight_bound (Prod.fst ∘ c) δ)] with v h l t u b
  refine dot (p v.1) (h t) (l t) (r:=u) (s:=v.2.2) ?_ ?_
  · change (ribbon δ c (v.1 + phase v.2.1,v.2.2)).1 - (ribbon δ c (v.1,v.2.2)).1 = _
    rw [← b]
    simp only [ribbon]
    ring
  change (ribbon δ c (v.1 + phase v.2.1,v.2.2)).2 - (ribbon δ c (v.1,v.2.2)).2 = _
  rw [← b]
  simp only [ribbon]
  ring

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
