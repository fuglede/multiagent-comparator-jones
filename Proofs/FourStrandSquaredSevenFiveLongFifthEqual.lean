import Proofs.FourStrandSquaredSevenFiveLongFifthCore
import Proofs.IntegerSignPolynomial

/-! Control the second derivative for equal first-fifth single squares. -/

namespace Jones.TL₄.FoldKernelTransfer

open IntegerSignPolynomial

private def ray (base : Int) (i : Nat) : IntegerSignPolynomial :=
  if base < 0 then const base-var i else const base+var i

private def onRay (base x : Int) : Prop := if base < 0 then x ≤ base else base ≤ x

private def offset (base x : Int) : Int := if base < 0 then base-x else x-base

private theorem offset_nonneg (base x : Int) (h : onRay base x) : 0 ≤ offset base x := by
  by_cases neg : base < 0 <;> simp only [onRay,offset,neg,ite_true,ite_false] at h ⊢ <;> omega

private theorem ray_eval (u : Nat → Int) (base x : Int) (i : Nat) (eq : u i=offset base x) :
    (ray base i).eval u=x := by
  by_cases neg : base < 0 <;> simp [ray,offset,neg,eq] <;> omega

private def edge [Mul K] (k : Int → K) (x t : K) (xPositive tPositive dPositive : Bool) : K :=
  if dPositive then
    if xPositive then (if tPositive then x*t else k 0) else (if tPositive then t else x*t)
  else
    if xPositive then (if tPositive then k 0 else x*t) else (if tPositive then x*t else t)

private def chart (x₀ t₀ z : Int) (dPositive : Bool) : IntegerSignPolynomial :=
  let x := ray x₀ 0
  let t := ray t₀ 1
  let boundary := edge const x t (x₀ > 0) (t₀ > 0) dPositive
  let d := if dPositive then boundary+const 3+var 2 else boundary-const 3-var 2
  fiveLongFifthCore const true (x-const 1) d t (const 1) (const z)

private def regions (z : Int) : List (Int × Int × Int) :=
  [(5,1,1),(5,(if z=0 then -3 else -2),-1),(-1,1,-1),(-1,-2,1)]

private def chartCheck (x₀ t₀ z mult : Int) : Bool :=
  (const mult*chart x₀ t₀ z true).positive && (const mult*chart x₀ t₀ z false).positive

set_option maxHeartbeats 650000 in
set_option maxRecDepth 8192 in
private theorem charts_checked (z : Int) (diff : z=0 ∨ z=1) :
    (regions z).all (fun (x₀,t₀,mult) => chartCheck x₀ t₀ z mult) = true := by
  rcases diff with rfl | rfl <;> decide +kernel

private theorem no_chart_root (x₀ t₀ mult x d t z : Int)
    (hit : (x₀,t₀,mult) ∈ regions z) (xRay : onRay x₀ x) (tRay : onRay t₀ t)
    (diff : z=0 ∨ z=1)
    (dBounds : (3 ≤ d ∧ t+3 ≤ d ∧ x*t+3 ≤ d) ∨ (d ≤ -3 ∧ d ≤ t-3 ∧ d ≤ x*t-3))
    (root : fiveLongFifthCore id true (x-1) d t 1 z=0) : False := by
  let dPositive : Bool := decide (0 < d)
  let boundary := edge id x t (x₀ > 0) (t₀ > 0) dPositive
  let slack := if dPositive then d-boundary-3 else boundary-d-3
  have dSlack : 0 ≤ slack := by
    have atEdge : boundary=0 ∨ boundary=t ∨ boundary=x*t := by
      by_cases xp : 0 < x₀ <;> by_cases tp : 0 < t₀ <;> by_cases dp : 0 < d <;>
        simp [boundary,edge,dPositive,xp,tp,dp]
    rcases dBounds with pos | neg
    · have dp : 0 < d := by omega
      simp only [slack,dPositive,decide_eq_true dp,ite_true]
      rcases atEdge with h | h | h <;> rw [h] <;> omega
    · have dp : ¬ 0 < d := by omega
      simp only [slack,dPositive,decide_eq_false dp,Bool.false_eq_true,ite_false]
      rcases atEdge with h | h | h <;> rw [h] <;> omega
  let u := fun i : Nat => if i=0 then offset x₀ x else if i=1 then offset t₀ t else slack
  have nonneg (i : Nat) : 0 ≤ u i := by
    by_cases h0 : i=0
    · simpa [u,h0] using offset_nonneg _ _ xRay
    · by_cases h1 : i=1
      · simpa [u,h0,h1] using offset_nonneg _ _ tRay
      · simpa [u,h0,h1] using dSlack
  have xValue := ray_eval u x₀ x 0 rfl
  have tValue := ray_eval u t₀ t 1 rfl
  have boundaryValue : (edge const (ray x₀ 0) (ray t₀ 1) (x₀ > 0) (t₀ > 0) dPositive).eval u=boundary := by
    by_cases xp : 0 < x₀ <;> by_cases tp : 0 < t₀ <;> by_cases dp : 0 < d <;>
      simp [edge,boundary,dPositive,xp,tp,dp,xValue,tValue]
  have du : u 2=slack := rfl
  have dValue : (if dPositive then
      edge const (ray x₀ 0) (ray t₀ 1) (x₀ > 0) (t₀ > 0) dPositive+const 3+var 2
      else edge const (ray x₀ 0) (ray t₀ 1) (x₀ > 0) (t₀ > 0) dPositive-const 3-var 2).eval u=d := by
    by_cases dp : dPositive=true
    · rw [ite_eq_left dp,eval_add,eval_add,boundaryValue,eval_const,eval_var,du]
      simp only [slack,ite_eq_left dp]
      omega
    · rw [ite_eq_right dp,eval_sub,eval_sub,boundaryValue,eval_const,eval_var,du]
      simp only [slack,ite_eq_right dp]
      omega
  have value : (const mult*chart x₀ t₀ z dPositive).eval u = mult*fiveLongFifthCore id true (x-1) d t 1 z := by
    let q := if dPositive then
      edge const (ray x₀ 0) (ray t₀ 1) (x₀ > 0) (t₀ > 0) dPositive+const 3+var 2
      else edge const (ray x₀ 0) (ray t₀ 1) (x₀ > 0) (t₀ > 0) dPositive-const 3-var 2
    change (const mult*fiveLongFifthCore const true (ray x₀ 0-const 1) q (ray t₀ 1) (const 1) (const z)).eval u = _
    simp only [fiveLongFifthCore,fiveLongFifthInitial,forwardSevenSecondCore,ite_true,
      eval_mul,eval_add,eval_sub,eval_const,xValue,tValue,show q.eval u=d from dValue,id_eq]
  have cert := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (charts_checked z diff) _ hit)
  have checked : (const mult*chart x₀ t₀ z dPositive).positive = true := by
    cases dPositive
    · exact cert.2
    · exact cert.1
  have pos := eval_pos_of_positive u nonneg _ checked
  rw [value,root,Int.mul_zero] at pos
  omega

/-- With equal first-fifth single squares and a nonzero sum of the fourth
and sixth exponents, the exact second derivative leaves only two sums. -/
theorem fiveLongFifthEqual_sum_small (x d t z : Int) (xLong : x ≤ -1 ∨ 5 ≤ x)
    (dLong : d ≤ -3 ∨ 3 ≤ d) (fLong : t-d ≤ -3 ∨ 3 ≤ t-d)
    (bLong : d-x*t ≤ -3 ∨ 3 ≤ d-x*t) (df : d*(t-d) < 0) (bd : 0 < (d-x*t)*d)
    (diff : z=0 ∨ z=1) (unbalanced : t ≠ 0)
    (root : fiveLongFifthCore id true (x-1) d t 1 z=0) : t= -1 ∨ (t= -2 ∧ z=0 ∧ 5 ≤ x) := by
  have dBounds : (3 ≤ d ∧ t+3 ≤ d ∧ x*t+3 ≤ d) ∨ (d ≤ -3 ∧ d ≤ t-3 ∧ d ≤ x*t-3) := by
    rcases dLong with low | high
    · right
      have bNeg := Int.neg_of_mul_pos_left bd (by omega : d < 0)
      have fPos := Int.pos_of_mul_neg_right df (by omega : d < 0)
      omega
    · left
      have bPos := Int.pos_of_mul_pos_left bd (by omega : 0 < d)
      have fNeg := Int.neg_of_mul_neg_right df (by omega : 0 < d)
      omega
  have no (x₀ t₀ mult : Int) (hit : (x₀,t₀,mult) ∈ regions z) (xr : onRay x₀ x) (tr : onRay t₀ t) : False :=
    no_chart_root x₀ t₀ mult x d t z hit xr tr diff dBounds root
  rcases xLong with xLow | xHigh
  · by_cases neg : t ≤ -2
    · exact (no (-1) (-2) 1 (by simp [regions]) (by simpa [onRay] using xLow) (by simpa [onRay] using neg)).elim
    by_cases pos : 1 ≤ t
    · exact (no (-1) 1 (-1) (by simp [regions]) (by simpa [onRay] using xLow) (by simpa [onRay] using pos)).elim
    exact .inl (by omega)
  · by_cases pos : 1 ≤ t
    · exact (no 5 1 1 (by simp [regions]) (by simpa [onRay] using xHigh) (by simpa [onRay] using pos)).elim
    rcases diff with rfl | rfl
    · by_cases neg : t ≤ -3
      · exact (no 5 (-3) (-1) (by decide) (by simpa [onRay] using xHigh) (by simpa [onRay] using neg)).elim
      omega
    · by_cases neg : t ≤ -2
      · exact (no 5 (-2) (-1) (by decide) (by simpa [onRay] using xHigh) (by simpa [onRay] using neg)).elim
      omega

end Jones.TL₄.FoldKernelTransfer
