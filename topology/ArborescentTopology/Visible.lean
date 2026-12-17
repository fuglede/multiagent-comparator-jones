import ArborescentTopology.FullTranslations

/-!
# Points visible from the upper and lower poles of a projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

variable (K) (i : Bool)

def clear (x : Four) : Prop :=
  ∀ y : K, dropHeight x = times (gauge (dropHeight x)) (view y.val) →
    0 < sign i * (x.1.2 - gauge (dropHeight x) * altitude y.val)

def visible := {x : RoundThree | clear K i x.val}

variable {K} (P : Projection K n)

include P in
theorem visible_open [CompactSpace K] : IsOpen (visible K i) := by
  let S := {z : RoundThree × K |
    dropHeight z.1.val = times (raySize z.1) (view z.2.val) ∧
    sign i * (z.1.val.1.2 - raySize z.1 * altitude z.2.val) ≤ 0}
  have d : Continuous (fun z : RoundThree × K => view z.2.val) :=
    P.view_cont.domRestrict.comp continuous_snd
  have a : Continuous (fun z : RoundThree × K => altitude z.2.val) :=
    P.altitude_cont.domRestrict.comp continuous_snd
  have r := raySize_cont
  have h : IsClosed S := by
    have j : IsClosed {z : RoundThree × K |
        dropHeight z.1.val = times (raySize z.1) (view z.2.val)} := by
      refine isClosed_eq ?_ ?_
      · unfold dropHeight;fun_prop
      · unfold times;fun_prop
    have l : IsClosed {z : RoundThree × K |
        sign i * (z.1.val.1.2 - raySize z.1 * altitude z.2.val) ≤ 0} :=
      isClosed_le (by fun_prop) continuous_const
    exact j.inter l
  have b : visible K i = (Prod.fst '' S)ᶜ := by
    ext x
    constructor
    · rintro k ⟨⟨_,y⟩,⟨u,v⟩,rfl⟩
      exact (k y u).not_ge v
    exact fun k y u => lt_of_not_ge fun v => k ⟨(x,y),⟨u,v⟩,rfl⟩
  rw [b]
  exact (isClosedMap_fst_of_compactSpace S h).isOpen_compl

theorem times_cancel {d : ℝ} (t : 0 < d) (p : Space) :
    times d⁻¹ (times d p) = p := by simp [times,t.ne']

theorem view_scale {x : RoundThree} (h : 0 < raySize x) :
    times (raySize x) (view x) = dropHeight x.val := by
  change times _ (times (raySize x)⁻¹ _) = _
  simp [times,h.ne']

include P in
theorem outside : visible K i ⊆ Kᶜ := by
  intro x a b
  have h := a ⟨x,b⟩ (view_scale (P.poles _ b)).symm
  change 0 < sign i * (x.val.1.2 - raySize x * (x.val.1.2 / raySize x)) at h
  rw [mul_div_cancel₀ _ (show raySize x ≠ 0 from (P.poles _ b).ne'),sub_self,mul_zero] at h
  exact lt_irrefl _ h

theorem clear_iff {p : Boundary} {t : ℝ} :
    atHeight p t ∈ visible K i ↔
      ∀ y : K, P.project y = p → 0 < sign i * (t - altitude y.val) := by
  let x := atHeight p t
  have s : 0 < raySize x := positive_at _ _
  have f (y : K) :
      dropHeight x.val = times (raySize x) (view y.val) ↔ P.project y = p := by
    constructor
    · intro k
      have u : view x = view y.val :=
        (congrArg (times (raySize x)⁻¹) k).trans (times_cancel s _)
      rw [show view x = _ from view_at p t,← P.project_view] at u
      exact double_square.choose.injective (Subtype.ext u.symm)
    intro k
    rw [← P.project_view,k,← view_at p t]
    exact (view_scale s).symm
  have a : x.val.1.2 = t * raySize x :=
    (div_eq_iff s.ne').mp (altitude_at p t)
  change (∀ y : K, dropHeight x.val = times (raySize x) (view y.val) →
    0 < sign i * (x.val.1.2 - raySize x * altitude y.val)) ↔ _
  simp only [f,a,mul_comm t,← mul_sub,mul_left_comm (sign i) (raySize x),
    mul_pos_iff_of_pos_left s]

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
