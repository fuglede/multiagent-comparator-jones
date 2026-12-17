import ArborescentTopology.CollarBoard
import ArborescentTopology.CircleMetricImports

/-!
# Open sets of uniformly increasing coordinates on a parametrized circle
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

/-- The lower bound is local, with no derivative required at corners. -/
def Rise (f : Angle → ℝ) (z : Angle) :=
  ∃ e : ℝ, 0 < e ∧ ∀ᶠ p : Angle × ℝ in 𝓝 (z,0), 0 < p.2 →
    e * p.2 ≤ f (p.1 + phase p.2) - f p.1

theorem rise_open (f : Angle → ℝ) : IsOpen {z | Rise f z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨e,h,k⟩
  have t : Continuous (fun z : Angle => (z,(0:ℝ))) :=
    continuous_id.prodMk continuous_const
  filter_upwards [(t.tendsto z).eventually k.eventually_nhds] with w a
  exact ⟨e,h,a⟩

theorem Rise.pos (p : Rise f z) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), f z < f (z + phase h) := by
  obtain ⟨e,l,k⟩ := p
  have t : Continuous (fun h : ℝ => (z,h)) := continuous_const.prodMk continuous_id
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds ((t.tendsto 0).eventually k)] with h a b
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos l a) (b a))

theorem Rise.opposite (p : Rise f z) : ¬ Rise (-f) z := by
  intro l
  obtain ⟨h,b,k⟩ := (p.pos.and l.pos).exists
  exact b.not_ge (neg_lt_neg_iff.mp k).le

def margin (f : Angle → ℝ) (z : Angle) :=
  if {y | Rise f y}ᶜ.Nonempty then Metric.infDist z {y | Rise f y}ᶜ else 1

theorem margin_pos : 0 < margin f z ↔ Rise f z := by
  unfold margin
  split
  next h => rw [← (rise_open f).isClosed_compl.notMem_iff_infDist_pos h]; simp
  next h =>
    exact iff_of_true zero_lt_one (by by_contra k; exact h ⟨z,k⟩)

theorem margin_bound (f : Angle → ℝ) : LipschitzWith 1 (margin f) := by
  unfold margin
  by_cases k : {y | Rise f y}ᶜ.Nonempty
  · simp only [k]
    exact Metric.lipschitz_infDist_pt _
  simp only [k]
  exact LipschitzWith.const' _

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
