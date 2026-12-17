import ArborescentTopology.Visible

/-!
# Contracting the visible set to its pole
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

variable {i : Bool} {x : Four} {P : Projection K n}

theorem clear.ne [Nonempty K] (h : clear K i x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨y⟩ := ‹Nonempty K›
  have t := h y (by simp [dropHeight,gauge,times];rfl)
  simp [dropHeight,gauge] at t

theorem clear.scale (h : clear K i x) {d : ℝ} (a : 0 < d) :
    clear K i (dilate d x) := by
  intro y u
  change times d (dropHeight x) = times (gauge (times d (dropHeight x))) (view y.val) at u
  rw [gauge_times _ a.le,show times (d * _) (view y.val) =
    times d (times (gauge (dropHeight x)) (view y.val)) by simp [times,mul_assoc]] at u
  have v := congrArg (times d⁻¹) u
  rw [times_cancel a,times_cancel a] at v
  change 0 < sign i * (d*x.1.2 - gauge (times d (dropHeight x)) * _)
  rw [gauge_times _ a.le,mul_assoc d,← mul_sub,mul_left_comm]
  exact mul_pos a (h _ v)

def slide (i : Bool) (t : I) (x : Four) : Four :=
  (((t.val*x.1.1.1,t.val*x.1.1.2),t.val*x.1.2 + (1-t.val)*sign i),t.val*x.2)

theorem clear.slide (h : clear K i x) (t : I) : clear K i (slide i t x) := by
  intro y u
  change 0 < sign i * (t.val*x.1.2 + (1-t.val)*sign i - gauge (times t.val (dropHeight x)) * _)
  rw [gauge_times _ t.prop.1]
  rcases t.prop.1.eq_or_lt with k|k
  · rw [← k]
    cases i <;> norm_num [sign]
  change times t.val (dropHeight x) = times (gauge (times t.val (dropHeight x))) (view y.val) at u
  rw [gauge_times _ k.le,show times (t.val * _) (view y.val) =
    times t.val (times (gauge (dropHeight x)) (view y.val)) by simp [times,mul_assoc]] at u
  have v := congrArg (times t.val⁻¹) u
  rw [times_cancel k,times_cancel k] at v
  have w := mul_pos k (h _ v)
  cases i <;> simp only [sign,ite_true,Bool.false_eq_true,ite_false] at w ⊢ <;>
    linarith [t.prop.2]

variable [Nonempty K]

def contract (i : Bool) (a : I × visible K i) : RoundThree :=
  let v : clear K i a.2.val.val := a.2.prop
  euclidean.normalize _ (v.slide a.1).ne

theorem contract_cont (i : Bool) :
    Continuous (contract (K := K) i) := by
  apply euclidean.continuous_normalize (f := fun a : I × visible K i => slide i a.1 a.2.val.val)
  · unfold slide;fun_prop
  intro z
  exact ((show clear K i z.2.val.val from z.2.prop).slide z.1).ne

theorem contract_in (i : Bool) (a : I × visible K i) : contract i a ∈ visible K i :=
  let v : clear K i a.2.val.val := a.2.prop
  (v.slide a.1).scale (inv_pos.mpr (euclidean.positive _ (v.slide a.1).ne))

theorem contract_one (i : Bool) (x : visible K i) : contract i (1,x) = x.val := by
  apply Subtype.ext
  change dilate (euclidean.length (slide i 1 x.val.val))⁻¹ (slide i 1 x.val.val) = x.val.val
  rw [show slide i 1 x.val.val = x.val.val by simp [slide],x.val.prop,inv_one,dilate_one]

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
