import ArborescentTopology.SlopeWeights

/-!
# Strict coordinate order survives small Lipschitz displacements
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

def diff (f L : Angle → ℝ) (p : Angle × ℝ × ℝ) :=
  (f (p.1 + phase p.2.1) + p.2.2 * L (p.1 + phase p.2.1)) -
    (f p.1 + p.2.2 * L p.1)

theorem diff_neg (f L : Angle → ℝ) (p : Angle × ℝ × ℝ) :
    diff (-f) (-L) p = -diff f L p := by
  simp only [diff,Pi.neg_apply]
  ring

theorem shift_bound (z : Angle) {h : ℝ} (k : 0 < h) : dist (z + phase h) z ≤ h := by
  rw [dist_eq_norm,add_sub_cancel_left]
  have b : ‖phase h‖ ≤ ‖h‖ :=
    QuotientAddGroup.norm_mk_le_norm (S:=AddSubgroup.zmultiples (2:ℝ))
  rwa [Real.norm_eq_abs,abs_of_pos k] at b

def Advances (f L : Angle → ℝ) (z : Angle) :=
  ∀ᶠ p : Angle × ℝ × ℝ in 𝓝 (z,0,0), 0 < p.2.1 → 0 < diff f L p

theorem Rise.advance (a : Rise f z) (b : LipschitzWith K L) : Advances f L z := by
  obtain ⟨e,k,w⟩ := a
  have t : Continuous (fun p : Angle × ℝ × ℝ => |p.2.2| * K) := by fun_prop
  have l : |(0:ℝ)| * K < e := by simpa
  have u : Continuous (fun p : Angle × ℝ × ℝ => (p.1,p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  filter_upwards [(u.tendsto (z,0,0)).eventually w,
    (t.tendsto (z,0,0)).eventually (gt_mem_nhds l)] with p h m q
  have s := (b.dist_le_mul (p.1 + phase p.2.1) p.1).trans
    (mul_le_mul_of_nonneg_left (shift_bound p.1 q) K.coe_nonneg)
  rw [Real.dist_eq] at s
  have d := mul_le_mul_of_nonneg_left s (abs_nonneg p.2.2)
  rw [← abs_mul,← mul_assoc] at d
  have o := (abs_le.mp d).1
  have i : e*p.2.1 ≤ f (p.1 + phase p.2.1) - f p.1 := h q
  have j := mul_lt_mul_of_pos_right (show |p.2.2| * K < e from m) q
  unfold diff
  linarith

theorem guided (f : Angle → ℝ) (z : Angle) (k : 0 < δ) (b : LipschitzWith K L) :
    ∀ᶠ p : Angle × ℝ × ℝ in 𝓝 (z,0,0), 0 < p.2.1 →
      weight δ f p.1 = 0 ∨ 0 < weight δ f p.1 * diff f L p := by
  by_cases a : Rise f z
  · filter_upwards [a.advance b,
      (continuous_fst.tendsto (z,(0:ℝ),(0:ℝ))).eventually (ramp_off k a.opposite)] with p v l h
    rw [weight,l,sub_zero]
    exact (ramp_nonneg δ f p.1).eq_or_lt.imp Eq.symm fun d => mul_pos d (v h)
  by_cases q : Rise (-f) z
  · filter_upwards [q.advance b.neg,
      (continuous_fst.tendsto (z,(0:ℝ),(0:ℝ))).eventually (ramp_off k a)] with p v l h
    rw [weight,l,zero_sub,neg_mul,← mul_neg,← diff_neg]
    exact (ramp_nonneg δ (-f) p.1).eq_or_lt.imp (fun d => neg_eq_zero.mpr d.symm)
      fun d => mul_pos d (v h)
  filter_upwards [(continuous_fst.tendsto (z,(0:ℝ),(0:ℝ))).eventually (weight_off k a q)]
    with p v _
  exact Or.inl v

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
