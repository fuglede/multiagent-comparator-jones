import ArborescentTopology.SlopeLocal

/-!
# A common interval of strict travel for nearby displaced points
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

def along (f L : Angle → ℝ) (z : Angle) (s t : ℝ) :=
  f (z + phase t) + s * L (z + phase t)

def Ordered (f L : Angle → ℝ) (z : Angle) (s : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∃ b, Travels (along f L z s) r b

theorem Advances.chords (q : Advances f L z) :
    ∀ᶠ u : (Angle × ℝ) × ℝ × ℝ in 𝓝 ((z,0),0,0), u.2.1 < u.2.2 →
      along f L u.1.1 u.1.2 u.2.1 < along f L u.1.1 u.1.2 u.2.2 := by
  let R (v : (Angle × ℝ) × ℝ × ℝ) := (v.1.1 + phase v.2.1, v.2.2-v.2.1,v.1.2)
  have g : Continuous R :=
    (continuous_fst.fst.add (phase_quotient.continuous.comp continuous_snd.fst)).prodMk
      ((continuous_snd.snd.sub continuous_snd.fst).prodMk continuous_fst.snd)
  have h : R ((z,0),0,0) = (z,0,0) := by
    simp [R,show phase 0 = 0 from rfl]
  have e := g.tendsto ((z,0),0,0)
  rw [h] at e
  filter_upwards [e.eventually q] with v t w
  have H : v.1.1 + phase v.2.1 + phase (v.2.2-v.2.1) = v.1.1 + phase v.2.2 := by
    change v.1.1 + phase v.2.1 + (phase v.2.2 - phase v.2.1) = _
    abel
  have A := t (sub_pos.mpr w)
  simp only [diff,R,H] at A
  exact sub_pos.mp A

theorem Advances.near (q : Advances f L z) :
    ∀ᶠ u : Angle × ℝ in 𝓝 (z,0), ∃ r : ℝ, 0 < r ∧ Travels (along f L u.1 u.2) r true := by
  obtain ⟨U,l,V,m,b⟩ := mem_nhds_prod_iff.mp q.chords
  obtain ⟨r,k,d⟩ := Metric.mem_nhds_iff.mp m
  have v {x : ℝ} (a : x ∈ Ioo (-r) r) : dist x 0 < r := by
    simpa [Real.dist_eq,abs_lt] using a
  filter_upwards [l] with u a
  refine ⟨r,k,?_⟩
  intro i j o p w
  have t := d (show (i,o) ∈ Metric.ball ((0:ℝ),(0:ℝ)) r by
    rw [Metric.mem_ball,Prod.dist_eq];exact max_lt (v j) (v p))
  exact b (show (u,i,o) ∈ U ×ˢ V from ⟨a,t⟩) w

theorem Fast.order (q : Fast f z) (b : LipschitzWith K L) :
    ∀ᶠ u : Angle × ℝ in 𝓝 (z,0), Ordered f L u.1 u.2 := by
  rcases q with h|h
  · filter_upwards [(h.advance b).near] with u a
    obtain ⟨r,k,l⟩ := a
    exact ⟨r,k,true,l⟩
  filter_upwards [(h.advance b.neg).near] with u a
  obtain ⟨r,k,l⟩ := a
  refine ⟨r,k,false,?_⟩
  intro i j o p w
  have g := l j p w
  simp only [along,Pi.neg_apply,mul_neg,← neg_add,neg_lt_neg_iff] at g
  exact g

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
