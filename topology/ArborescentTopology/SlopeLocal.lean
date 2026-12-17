import ArborescentTopology.SlopeStrip

/-!
# Local injectivity at every point of the core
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

theorem Nonzero.distinct (p : Nonzero δ c) (k : 0 < δ) (z : Angle) :
    ∀ᶠ v : (Angle × ℝ) × Angle × ℝ in 𝓝 ((z,0),(z,0)),
      ribbon δ c v.1 = ribbon δ c v.2 → v.1 = v.2 := by
  obtain ⟨U,l,V,m,g⟩ := mem_nhds_prod_iff.mp (p.ahead k)
  have f : Continuous (fun v : (Angle × ℝ) × Angle × ℝ => v.2.1 - v.1.1) :=
    continuous_snd.fst.sub continuous_fst.fst
  have b : phase '' (U ∩ (fun x : ℝ => -x) ⁻¹' U) ∈ 𝓝 (z-z) := by
    rw [sub_self]
    apply phase_quotient.isOpenMap.image_mem_nhds (x:=(0:ℝ))
    exact inter_mem l ((continuous_neg.tendsto 0) (by rwa [neg_zero]))
  filter_upwards [(f.tendsto ((z,0),(z,0))) b,
    (continuous_fst.snd.tendsto ((z,(0:ℝ)),(z,(0:ℝ)))) m,
    (continuous_snd.snd.tendsto ((z,(0:ℝ)),(z,(0:ℝ)))) m] with v t a d e
  obtain ⟨h,⟨j,o⟩,q⟩ := t
  change phase h = v.2.1 - v.1.1 at q
  rcases lt_trichotomy h 0 with i|i|i
  · have u : v.2.1 + phase (-h) = v.1.1 := by
      change v.2.1 + -phase h = _
      rw [q]
      abel
    apply False.elim
    apply g (show (-h,v.1.2) ∈ U ×ˢ V from ⟨o,a⟩) v.2.1 (neg_pos.mpr i) v.2.2
    rw [u]
    exact e.symm
  · rw [i] at q
    have u : v.1.1 = v.2.1 := (sub_eq_zero.mp q.symm).symm
    apply Prod.ext u
    apply p.fiber v.1.1
    exact e.trans (by rw [u])
  have u : v.1.1 + phase h = v.2.1 := by rw [q]; abel
  apply False.elim
  apply g (show (h,v.2.2) ∈ U ×ˢ V from ⟨j,d⟩) v.1.1 i v.1.2
  rw [u]
  exact e

theorem Nonzero.immersed (p : Nonzero δ c) (k : 0 < δ) (h : Continuous c) :
    Immersed (ribbon δ c) := by
  refine ⟨ribbon_cont δ h,fun z => ?_⟩
  obtain ⟨U,l,V,m,g⟩ := mem_nhds_prod_iff.mp (p.distinct k z)
  refine ⟨U ∩ V,inter_mem l m,?_⟩
  intro x a y b e
  exact g (show (x,y) ∈ U ×ˢ V from ⟨a.1,b.2⟩) e

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
