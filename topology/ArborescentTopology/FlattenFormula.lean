import ArborescentTopology.FlattenShear

/-!
# Straightening projection fibers into vertical lines in stereographic coordinates
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

def planar (x : Four) : Space := Geometry.scale x.1 (denom x)

theorem identity (x : Four) :
    x.1.1.1^2 + x.1.1.2^2 = (denom x)^2 + 2*x.2*denom x := by
  have v := Real.sq_sqrt (squares_nonneg (dropHeight x))
  unfold denom Geometry.radius
  simp only [squares,dropHeight] at v ⊢
  linarith

theorem corrected {x : Four} (v : 0 < denom x) (h : a*|x.1.2| ≤ denom x) :
    (adjust a 1 x).2 = denom x * (Brown.base (planar x) / 2 - 1) := by
  simp only [adjust,corr,max_eq_left h,show ((1:I):ℝ)=1 from rfl,one_mul,Brown.base,planar,Geometry.scale]
  field_simp
  linear_combination -(identity x)

theorem straightened (k : 0 < a) {p : RoundThree} (v : 0 < denom p.val)
    (h : a*|p.val.1.2| ≤ denom p.val) :
    move (adjust_change k 1) p = Brown.embedPt (planar p.val) := by
  let x := p.val
  let B := Brown.base (planar x)
  have b : 0 < B := Brown.base_pos _
  have g : 0 < denom x := v
  obtain ⟨l,w,e⟩ := norm_scale ((adjust_change k 1).nz p)
  apply unique one_pos (mul_pos w (mul_pos g (half_pos b)))
  rw [dilate_one]
  unfold move
  rw [e,← dilate_mul]
  apply congrArg (dilate l)
  have u := corrected v h
  apply Prod.ext
  · change x.1 = times (denom x * (B/2))
      ((2*(planar x).1.1/B,2*(planar x).1.2/B),2*(planar x).2/B)
    apply Prod.ext
    · apply Prod.ext <;> simp only [times,planar,Geometry.scale] <;> field_simp
    simp only [times,planar,Geometry.scale]
    field_simp
  rw [u]
  change denom x * (B/2-1) = denom x * (B/2) * (1-2/B)
  field_simp

theorem height_le (p : RoundThree) : |p.val.1.2| ≤ 1 := by
  have v := (round_iff _).mp p.prop
  unfold squares at v
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg p.val.1.1.1,sq_nonneg p.val.1.1.2,sq_nonneg p.val.2]

theorem on_compact (c : IsCompact K) (l : ∀ p ∈ K, 0 < denom p.val) :
    Ambient K ((Brown.embedPt ∘ planar ∘ Subtype.val) '' K) := by
  obtain ⟨a,k,m⟩ := c.exists_forall_le' (denom_cont.comp continuous_subtype_val).continuousOn l
  have v : ∀ x, adjust a 0 x = x := by intro x; simp [adjust]
  have h := motion (adjust_change k) (adjust_cont k) v K
  refine h.trans ?_
  have e : move (adjust_change k 1) '' K = (Brown.embedPt ∘ planar ∘ Subtype.val) '' K :=
    image_congr fun p t => straightened k (l p t)
      ((mul_le_of_le_one_right k.le (height_le p)).trans (m p t))
  rw [e]
  exact ambient_refl _

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
