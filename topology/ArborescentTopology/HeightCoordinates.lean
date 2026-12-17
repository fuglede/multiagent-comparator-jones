import ArborescentTopology.FewBridges

/-!
# Coordinates for the spherical projection away from its two poles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison
attribute [local irreducible] Ball.pt hem

variable {K : Set RoundThree} {n : ℕ}

def raySize (x : RoundThree) := gauge (dropHeight x.val)

def altitude (x : RoundThree) := x.val.1.2 / raySize x

def onRay (p : Boundary) (a : ℝ) : Four := (((direction p).val.1,a),(direction p).val.2)

theorem ray_unit (p : Boundary) (a : ℝ) : gauge (dropHeight (onRay p a)) = 1 :=
  (direction p).prop

theorem ray_ne (p : Boundary) (a : ℝ) : onRay p a ≠ 0 := by
  intro e
  have v := ray_unit p a
  rw [e] at v
  simp [dropHeight,gauge] at v

def atHeight (p : Boundary) (a : ℝ) := euclidean.normalize (onRay p a) (ray_ne p a)

theorem atHeight_cont : Continuous (fun z : Boundary × ℝ => atHeight z.1 z.2) := by
  apply euclidean.continuous_normalize (f := fun z : Boundary × ℝ => onRay z.1 z.2)
  have := direction_continuous
  unfold onRay
  fun_prop

theorem raySize_at (p : Boundary) (a : ℝ) :
    raySize (atHeight p a) = (euclidean.length (onRay p a))⁻¹ := by
  let d := (euclidean.length (onRay p a))⁻¹
  have v : 0 < d := inv_pos.mpr (euclidean.positive _ (ray_ne p a))
  change gauge (times d (direction p).val) = d
  rw [gauge_times d v.le,(direction p).prop,mul_one]

theorem positive_at (p : Boundary) (a : ℝ) : 0 < raySize (atHeight p a) := by
  rw [raySize_at]
  exact inv_pos.mpr (euclidean.positive _ (ray_ne p a))

theorem view_at (p : Boundary) (a : ℝ) : view (atHeight p a) = (direction p).val := by
  let d := (euclidean.length (onRay p a))⁻¹
  have v := positive_at p a
  rw [raySize_at] at v
  change times (raySize (atHeight p a))⁻¹ (times d (direction p).val) = _
  rw [raySize_at]
  simp only [d,times,inv_mul_cancel_left₀ v.ne']

theorem altitude_at (p : Boundary) (a : ℝ) : altitude (atHeight p a) = a := by
  rw [altitude,raySize_at]
  exact mul_div_cancel_left₀ _ (inv_pos.mpr (euclidean.positive _ (ray_ne p a))).ne'

theorem atHeight_eq {p q : Boundary} {a b : ℝ} (e : atHeight p a = atHeight q b) :
    p = q ∧ a = b := by
  have v := congrArg view e
  rw [view_at,view_at] at v
  exact ⟨double_square.choose.injective (Subtype.ext v),by rw [← altitude_at p a,e,altitude_at]⟩

theorem recover {x : RoundThree} (h : 0 < raySize x) {p : Boundary}
    (v : (direction p).val = view x) : atHeight p (altitude x) = x := by
  have e : onRay p (altitude x) = dilate (raySize x)⁻¹ x.val := by
    rw [onRay,v]
    exact Prod.ext (Prod.ext rfl (by rw [altitude,div_eq_inv_mul];rfl)) rfl
  apply Subtype.ext
  change dilate (euclidean.length (onRay p (altitude x)))⁻¹ (onRay p (altitude x)) = _
  rw [e,euclidean.mul _ (inv_pos.mpr h).le,x.prop,mul_one,inv_inv,dilate_mul,
    mul_inv_cancel₀ h.ne',dilate_one]

theorem coordinates {x : RoundThree} (h : 0 < raySize x) :
    ∃ p, (direction p).val = view x ∧ atHeight p (altitude x) = x := by
  obtain ⟨p,e⟩ := double_square.choose.surjective ⟨_,view_unit x h⟩
  have v : (direction p).val = view x := congrArg Subtype.val e
  exact ⟨p,v,recover h v⟩

theorem coordinate_inj {x y : RoundThree} (h : 0 < raySize x) (k : 0 < raySize y)
    (e : view x = view y) (d : altitude x = altitude y) : x = y := by
  obtain ⟨p,v,a⟩ := coordinates h
  exact a.symm.trans (by rw [d];exact recover k (v.trans e))

theorem raySize_cont : Continuous raySize := by unfold raySize gauge dropHeight;fun_prop

theorem Projection.view_cont (h : Projection K n) : ContinuousOn view K := by
  intro x a
  apply ContinuousAt.continuousWithinAt
  have := raySize_cont
  have d : raySize x ≠ 0 := (h.poles _ a).ne'
  change ContinuousAt (fun y : RoundThree => times (raySize y)⁻¹ (dropHeight y.val)) x
  unfold times dropHeight
  fun_prop

theorem Projection.altitude_cont (h : Projection K n) : ContinuousOn altitude K :=
  ContinuousOn.div (by fun_prop) raySize_cont.continuousOn (fun x a => (h.poles x a).ne')

end Jones.Arborescent.Pillow.Geometry.Screen
