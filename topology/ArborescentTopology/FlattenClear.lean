import ArborescentTopology.FlattenTilt

/-!
# Avoiding the pole makes the stereographic denominator strictly positive
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

variable {p : Plane}

theorem denom_zero (g : ¬ 0 < denom x) : x.1.1 = 0 ∧ 0 ≤ x.2 := by
  have b : Geometry.radius (dropHeight x) ≤ x.2 := sub_nonpos.mp (not_lt.mp g)
  have w : 0 ≤ Geometry.radius (dropHeight x) := Real.sqrt_nonneg _
  have j := (sq_le_sq₀ w (w.trans b)).mpr b
  rw [Geometry.radius,Real.sq_sqrt (squares_nonneg _)] at j
  simp only [squares,dropHeight] at j
  have h₁ := sq_nonneg x.1.1.1
  have h₂ := sq_nonneg x.1.1.2
  exact ⟨Prod.ext (sq_eq_zero_iff.mp (by linarith))
    (sq_eq_zero_iff.mp (by linarith)),w.trans b⟩

theorem rear_ray {x : RoundThree} (h : 0 < raySize x) (q : ¬ 0 < denom (orient p x.val)) :
    view x = rear p := by
  obtain ⟨a,b⟩ := denom_zero q
  rw [orient_apply] at a b
  have k : dropHeight x.val = times (-x.val.2) (p,-1) := by
    have u := congrArg Prod.fst a
    have v := congrArg Prod.snd a
    simp only [Prod.fst_zero,Prod.snd_zero] at u v
    unfold dropHeight times
    exact Prod.ext (Prod.ext (by dsimp;linarith) (by dsimp;linarith)) (by dsimp;ring)
  change 0 ≤ -x.val.2 at b
  have t := h
  rw [raySize,k,gauge_times _ b] at t
  have l : -x.val.2 ≠ 0 := by intro m; rw [m,zero_mul] at t; exact t.false
  rw [view,k,gauge_times _ b]
  simp only [rear,times,mul_inv_rev,← mul_assoc,inv_mul_cancel_right₀ l]

theorem Avoids.positive (m : Avoids K p) (P : Projection K n) (x : K) :
    0 < denom (orient p x.val.val) :=
  by_contra fun l => m x.val x.prop (rear_ray (P.poles _ x.prop) l)

theorem planar_scale (k : 0 < a) (x : Four) : planar (dilate a x) = planar x := by
  rw [planar,denom_scale k.le,planar]
  simp only [dilate,Geometry.scale,times,mul_div_mul_left _ _ k.ne']

def picture (p : Plane) (x : K) := planar (orient p x.val.val)

theorem Avoids.ambient (m : Avoids K p) (P : Projection K n) (c : IsCompact K) :
    Ambient (mirror '' K) (range (Brown.embedPt ∘ (picture p : K → Space))) := by
  let f := move (tilt_change p 1) ∘ mirror
  have g : Continuous f :=
    (euclidean.continuous_normalize
      ((tilt_cont p).comp (continuous_const.prodMk continuous_subtype_val))
      ((tilt_change p 1).nz)).comp mirror.continuous
  have l := motion (tilt_change p) (tilt_cont p) (tilt_start p) (mirror '' K)
  rw [image_image] at l
  have v (x : K) : ∃ t, 0 < t ∧ (f x.val).val = dilate t (orient p x.val.val) :=
    norm_scale ((tilt_change p 1).nz (mirror x.val))
  have b : ∀ q ∈ f '' K, 0 < denom q.val := by
    rintro _ ⟨x,h,rfl⟩
    obtain ⟨t,a,j⟩ := v ⟨x,h⟩
    rw [j,denom_scale a.le]
    exact mul_pos a (m.positive P ⟨x,h⟩)
  have e (x : K) : planar (f x.val).val = picture p x := by
    obtain ⟨t,a,j⟩ := v x
    rw [j,planar_scale a]
    rfl
  refine (l.trans (on_compact (c.image g) b)).trans ?_
  have u : (Brown.embedPt ∘ planar ∘ Subtype.val) '' (f '' K) =
      range (Brown.embedPt ∘ (picture p : K → Space)) := by
    ext z
    constructor
    · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩
      exact ⟨⟨x,h⟩,congrArg Brown.embedPt (e ⟨x,h⟩).symm⟩
    rintro ⟨x,rfl⟩
    exact ⟨_,⟨_,x.prop,rfl⟩,congrArg Brown.embedPt (e x)⟩
  rw [← u]
  exact ambient_refl _

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
