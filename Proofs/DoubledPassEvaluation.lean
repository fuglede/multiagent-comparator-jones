import Proofs.DoubledPassCircles
import Proofs.ExactJonesEvaluator
import Proofs.SparseLaurentEvaluation
import Proofs.JonesStabilization

/-! Exact evaluation of two descending passes by a recurrence on pairs
of crossings, using the local closure-circle identities. -/

namespace Jones.DoubledPassEvaluation

open DoubledPassCircles SparseLaurent
open StabilizationSmoothing (Rows widenRow)

/-- The factor for one closed circle in the bracket. -/
def loop (a : Rat) : Rat := -(a ^ (2 : Int)) - a ^ (-2 : Int)

private theorem evaluate_timesLoop (a : Rat) (ha : a ≠ 0) (p : Polynomial) :
    evaluate a (timesLoop p) = loop a * evaluate a p := by
  rw [timesLoop,evaluate_addShift _ ha,evaluate_addShift _ ha]
  simp only [show evaluate a [] = 0 from rfl,Rat.zero_add,Rat.intCast_neg,Rat.intCast_one,loop]
  grind

private theorem evaluate_loopPolynomial (a : Rat) (ha : a ≠ 0) (m : Nat) :
    evaluate a (loopPolynomial m) = loop a ^ m := by
  induction m with
  | zero => simp [loopPolynomial,timesLoopPower,evaluate,Rat.mul_one,Rat.add_zero]
  | succ m ih =>
    change evaluate a (timesLoop (loopPolynomial m)) = _
    rw [evaluate_timesLoop a ha,ih,Rat.pow_succ,Rat.mul_comm]

private def weighted (a : Rat) (w : BraidWord n) (f : Rows n → Rat) : Rat :=
  ((bracketStates w).map fun (rs,e) => a ^ e * f rs).sum

private theorem sum_add (xs : List α) (f g : α → Rat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind

private theorem sum_scale (xs : List α) (k : Rat) (f : α → Rat) :
    (xs.map fun x => k * f x).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp [Rat.mul_zero]
  | cons x xs ih => simp [List.map_cons,List.sum_cons,ih,Rat.mul_add]

private theorem weighted_add (a : Rat) (w : BraidWord n) (f g : Rows n → Rat) :
    weighted a w (fun r => f r + g r) = weighted a w f + weighted a w g := by
  simp only [weighted,Rat.mul_add]
  exact sum_add _ _ _

private theorem weighted_scale (a k : Rat) (w : BraidWord n) (f : Rows n → Rat) :
    weighted a w (fun r => k * f r) = k * weighted a w f := by
  have swap (x y : Rat) : x * (k*y) = k * (x*y) := by
    rw [← Rat.mul_assoc,Rat.mul_comm x k,Rat.mul_assoc]
  simp only [weighted,swap,sum_scale]

private theorem weighted_cons (a : Rat) (ha : a ≠ 0) (c : Crossing n) (w : BraidWord n) (f : Rows n → Rat) :
    weighted a (c::w) f =
      a ^ c.sign.exponent * weighted a w (fun rs => f ((c.index,.vertical)::rs)) +
      a ^ (-c.sign.exponent) * weighted a w (fun rs => f ((c.index,.capCup)::rs)) := by
  unfold weighted
  rw [bracketStates]
  induction bracketStates w with
  | nil => simp [Rat.mul_zero,Rat.add_zero]
  | cons state tail ih =>
    obtain ⟨rs,e⟩ := state
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,
      Int.sub_eq_add_neg,Rat.zpow_add ha]
    grind

private theorem weighted_append (a : Rat) (ha : a ≠ 0) (u v : BraidWord n) (f : Rows n → Rat) :
    weighted a (u ++ v) f = weighted a u (fun ru => weighted a v (fun rv => f (ru ++ rv))) := by
  induction u generalizing f with
  | nil => simp [weighted,bracketStates,Rat.one_mul,Rat.add_zero]
  | cons c u ih =>
    simp only [List.cons_append,weighted_cons a ha,ih]

private theorem weighted_widen (a : Rat) (ha : a ≠ 0) (w : BraidWord n) (f : Rows (n+1) → Rat) :
    weighted a (w.map Crossing.widen) f = weighted a w (fun rs => f (rs.map widenRow)) := by
  induction w generalizing f with
  | nil => rfl
  | cons c w ih => simp only [List.map_cons,weighted_cons a ha,ih]; rfl

private def addResolved (p : Polynomial) (state : Rows n × Int) : Polynomial :=
  addShift p (loopPolynomial (componentCount state.1 - 1)) state.2 1

private theorem evaluate_foldResolved (a : Rat) (ha : a ≠ 0) (ss : List (Rows n × Int)) (p : Polynomial) :
    evaluate a (ss.foldl addResolved p) = evaluate a p +
      (ss.map fun (rows,s) => a ^ s * loop a ^ (componentCount rows - 1)).sum := by
  induction ss generalizing p with
  | nil => simp [Rat.add_zero]
  | cons state ss ih =>
    obtain ⟨rows,s⟩ := state
    simp only [List.foldl_cons,ih,addResolved,evaluate_addShift _ ha,evaluate_loopPolynomial _ ha,
      List.map_cons,List.sum_cons,Rat.intCast_one,Rat.one_mul]
    exact Rat.add_assoc ..

private def scalar (a : Rat) (w : BraidWord n) : Rat :=
  (Khovanov.paritySign (Khovanov.writhe w) : Rat) * a ^ (-3 * Khovanov.writhe w)

private theorem scaled_evaluate_referencePolynomial (a : Rat) (ha : a ≠ 0) (w : BraidWord n) :
    loop a * evaluate a (ExactEvaluator.referencePolynomial ⟨n,w⟩) =
      scalar a w * weighted a w (fun rs => loop a ^ componentCount rs) := by
  change loop a * evaluate a (addShift [] ((bracketStates w).foldl addResolved [])
    (-3 * Khovanov.writhe w) (Khovanov.paritySign (Khovanov.writhe w))) = _
  rw [evaluate_addShift _ ha,evaluate_foldResolved _ ha]
  simp only [show evaluate a [] = 0 from rfl,Rat.zero_add]
  have weight (rs : Rows n) : loop a ^ componentCount rs = loop a * loop a ^ (componentCount rs - 1) := by
    have pos := Jones.componentCount_positive rs
    rw (occs := .pos [1]) [show componentCount rs = componentCount rs - 1 + 1 by omega]
    rw [Rat.pow_succ,Rat.mul_comm]
  change loop a * (scalar a w * weighted a w (fun rs => loop a ^ (componentCount rs - 1))) = _
  rw [show (fun rs : Rows n => loop a ^ componentCount rs) =
    (fun rs => loop a * loop a ^ (componentCount rs-1)) from funext weight,weighted_scale]
  rw [← Rat.mul_assoc,Rat.mul_comm (loop a) (scalar a w),Rat.mul_assoc]

/-- A descending braid pass assembled from one sign per gap. -/
def word (pick : Sign × Sign → Sign) : (signs : List (Sign × Sign)) → BraidWord signs.length
  | [] => []
  | s::ss => ⟨Fin.last ss.length,pick s⟩ :: (word pick ss).map Crossing.widen

private def weight (a : Rat) (s : Sign × Sign) (x y : Bool) : Rat :=
  a ^ ((if x then -s.1.exponent else s.1.exponent) + (if y then -s.2.exponent else s.2.exponent))

private def pairSum (a : Rat) : (signs : List (Sign × Sign)) → (Rows signs.length → Rows signs.length → Rat) → Rat
  | [], f => f [] []
  | s::ss, f =>
    let next (x y : Bool) := weight a s x y * pairSum a ss
        (fun u v => f (outer ss.length x :: u.map widenRow) (outer ss.length y :: v.map widenRow))
    next false false + next false true + next true false + next true true

private theorem pairSum_weighted (a : Rat) (ha : a ≠ 0) (signs : List (Sign × Sign))
    (f : Rows signs.length → Rows signs.length → Rat) :
    pairSum a signs f = weighted a (word Prod.fst signs) (fun u => weighted a (word Prod.snd signs) (f u)) := by
  induction signs with
  | nil => simp [pairSum,word,weighted,bracketStates,Rat.one_mul,Rat.add_zero]
  | cons s ss ih =>
    simp only [pairSum,word,weighted_cons a ha,weighted_widen a ha,weighted_add,weighted_scale,ih,weight,
      ite_true,ite_false,Bool.false_eq_true,outer,routing,Rat.zpow_add ha,
      Rat.mul_add,Rat.mul_assoc,Rat.add_assoc]

private theorem pairSum_scale (a k : Rat) (ha : a ≠ 0) (signs : List (Sign × Sign))
    (f : Rows signs.length → Rows signs.length → Rat) :
    pairSum a signs (fun u v => k * f u v) = k * pairSum a signs f := by
  rw [pairSum_weighted a ha,pairSum_weighted a ha]
  simp only [weighted_scale]

private def circlesWeight (a : Rat) (u v : Rows n) : Rat := loop a ^ componentCount (u ++ v)

private def extraLoop (a : Rat) (x y : Bool) : Rat := if x || y then 1 else loop a

private theorem first_not_double (a : Rat) (ha : a ≠ 0) (tail : List (Sign × Sign))
    (x y : Bool) (atMostOne : x = false ∨ y = false) :
    pairSum a tail (fun u v => circlesWeight a
      (outer tail.length x :: u.map widenRow) (outer tail.length y :: v.map widenRow)) =
      extraLoop a x y * pairSum a tail (circlesWeight a) := by
  have weights : (fun (u v : Rows tail.length) => circlesWeight a
      (outer tail.length x :: u.map widenRow) (outer tail.length y :: v.map widenRow)) =
      (fun u v => extraLoop a x y * circlesWeight a u v) := by
    funext u v
    unfold circlesWeight extraLoop
    have h := cons_cases u v x y atMostOne
    change componentCount ((outer tail.length x :: u.map widenRow) ++ (outer tail.length y :: v.map widenRow)) =
      componentCount (u ++ v) + (if x || y then 0 else 1) at h
    rw [h]
    split <;> simp [Rat.pow_succ,Rat.mul_comm,Rat.one_mul]
  rw [weights,pairSum_scale a _ ha]

private theorem second_not_double (a : Rat) (ha : a ≠ 0) (tail : List (Sign × Sign))
    (x y : Bool) (atMostOne : x = false ∨ y = false) :
    pairSum a tail (fun u v => circlesWeight a
      (outer (tail.length+1) true :: (outer tail.length x :: u.map widenRow).map widenRow)
      (outer (tail.length+1) true :: (outer tail.length y :: v.map widenRow).map widenRow)) =
      (loop a * extraLoop a x y) * pairSum a tail (circlesWeight a) := by
  have weights : (fun (u v : Rows tail.length) => circlesWeight a
      (outer (tail.length+1) true :: (outer tail.length x :: u.map widenRow).map widenRow)
      (outer (tail.length+1) true :: (outer tail.length y :: v.map widenRow).map widenRow)) =
      (fun u v => (loop a * extraLoop a x y) * circlesWeight a u v) := by
    funext u v
    have count : componentCount
          ((outer (tail.length+1) true :: (outer tail.length x :: u.map widenRow).map widenRow) ++
            (outer (tail.length+1) true :: (outer tail.length y :: v.map widenRow).map widenRow)) =
        componentCount ((outer tail.length x :: u.map widenRow) ++ (outer tail.length y :: v.map widenRow)) + 1 := by
      cases x <;> cases y
      · exact double_pass_left_clear u v false
      · exact double_pass_left_clear u v true
      · exact double_pass_right_clear u v
      · simp at atMostOne
    unfold circlesWeight extraLoop
    have h := cons_cases u v x y atMostOne
    change componentCount ((outer tail.length x :: u.map widenRow) ++ (outer tail.length y :: v.map widenRow)) =
      componentCount (u ++ v) + (if x || y then 0 else 1) at h
    rw [count,h]
    split <;> simp [Rat.pow_succ,Rat.mul_one] <;> grind
  rw [weights,pairSum_scale a _ ha]

private theorem second_both_double (a : Rat) (tail : List (Sign × Sign)) :
    pairSum a tail (fun u v => circlesWeight a
      (outer (tail.length+1) true :: (outer tail.length true :: u.map widenRow).map widenRow)
      (outer (tail.length+1) true :: (outer tail.length true :: v.map widenRow).map widenRow)) =
      pairSum a tail (circlesWeight a) := by
  apply congrArg (pairSum a tail)
  funext u v
  exact congrArg (fun m : Nat => loop a ^ m) (double_pass_both_caps u v)

private def withoutDouble (a : Rat) (s : Sign × Sign) : Rat :=
  loop a * weight a s false false + weight a s false true + weight a s true false

private theorem pairSum_step_split (a : Rat) (ha : a ≠ 0) (s : Sign × Sign) (tail : List (Sign × Sign)) :
    pairSum a (s::tail) (circlesWeight a) =
      withoutDouble a s * pairSum a tail (circlesWeight a) + weight a s true true *
        pairSum a tail (fun u v => circlesWeight a
          (outer tail.length true :: u.map widenRow) (outer tail.length true :: v.map widenRow)) := by
  rw [pairSum]
  dsimp only
  rw [first_not_double a ha tail false false (.inl rfl),
    first_not_double a ha tail false true (.inl rfl),first_not_double a ha tail true false (.inr rfl)]
  simp only [extraLoop,withoutDouble,Bool.false_or,Bool.true_or,ite_true,Bool.false_eq_true,ite_false,Rat.one_mul]
  grind

private theorem pairSum_double_tail (a : Rat) (ha : a ≠ 0) (t : Sign × Sign) (ss : List (Sign × Sign)) :
    pairSum a (t::ss) (fun u v => circlesWeight a
      (outer (t::ss).length true :: u.map widenRow) (outer (t::ss).length true :: v.map widenRow)) =
      (loop a * withoutDouble a t + weight a t true true) * pairSum a ss (circlesWeight a) := by
  rw [pairSum]
  dsimp only [List.length_cons]
  rw [second_not_double a ha ss false false (.inl rfl),
    second_not_double a ha ss false true (.inl rfl), second_not_double a ha ss true false (.inr rfl),
    second_both_double a ss]
  simp [extraLoop,withoutDouble,Rat.mul_one]
  grind

/-- Evaluate the sum with one loop factor per circle. A pair of adjacent
double caps uses just one recurrence step for both gaps. -/
def bracketValue (a : Rat) : List (Sign × Sign) → Rat
  | [] => loop a
  | [s] => (withoutDouble a s + loop a * weight a s true true) * loop a
  | s::t::tail => withoutDouble a s * bracketValue a (t::tail) +
      weight a s true true * (loop a * withoutDouble a t + weight a t true true) * bracketValue a tail

private theorem pairSum_circle_value (a : Rat) (ha : a ≠ 0) (signs : List (Sign × Sign)) :
    pairSum a signs (circlesWeight a) = bracketValue a signs := by
  cases signs with
  | nil => simp [pairSum,bracketValue,circlesWeight,show componentCount ([] : Rows 0) = 1 from rfl]
  | cons s tail =>
    cases tail with
    | nil =>
      rw [pairSum_step_split a ha,bracketValue]
      have empty : pairSum a [] (circlesWeight a) = loop a := by
        simp [pairSum,circlesWeight,show componentCount ([] : Rows 0) = 1 from rfl]
      rw [empty,pairSum]
      change withoutDouble a s * loop a + weight a s true true *
        loop a ^ componentCount ([outer 0 true,outer 0 true] : Rows 1) = _
      rw [show componentCount ([outer 0 true,outer 0 true] : Rows 1) = 2 by decide +kernel]
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
      grind
    | cons t ss =>
      rw [pairSum_step_split a ha,bracketValue,pairSum_double_tail a ha,
        pairSum_circle_value a ha (t::ss),pairSum_circle_value a ha ss,Rat.mul_assoc]
termination_by signs.length
decreasing_by all_goals (simp_wf <;> omega)

/-- The recurrence computes the rational Jones value times one loop
factor, using the writhe normalization of the exact state sum. -/
theorem scaled_evaluate_two_pass (a : Rat) (ha : a ≠ 0) (signs : List (Sign × Sign)) :
    let w := word Prod.fst signs ++ word Prod.snd signs
    loop a * evaluate a (ExactEvaluator.referencePolynomial ⟨signs.length,w⟩) =
      scalar a w * bracketValue a signs := by
  dsimp only
  rw [scaled_evaluate_referencePolynomial a ha,weighted_append a ha]
  change scalar a (word Prod.fst signs ++ word Prod.snd signs) *
    weighted a (word Prod.fst signs) (fun u => weighted a (word Prod.snd signs) (circlesWeight a u)) = _
  rw [← pairSum_weighted a ha signs (circlesWeight a),pairSum_circle_value a ha]

/-- The rational Jones value times the loop factor, computed by the
recurrence over the two passes. -/
def scaledValue (a : Rat) (signs : List (Sign × Sign)) : Rat :=
  scalar a (word Prod.fst signs ++ word Prod.snd signs) * bracketValue a signs

/-- Any unit Jones polynomial passes the exact rational test. -/
theorem scaledValue_of_unit (a : Rat) (ha : a ≠ 0) (signs : List (Sign × Sign))
    (unit : jonesCoefficient ⟨signs.length,word Prod.fst signs ++ word Prod.snd signs⟩ = oneCoefficient) :
    scaledValue a signs = loop a := by
  have same := scaled_evaluate_two_pass a ha signs
  change loop a * evaluate a (ExactEvaluator.referencePolynomial
    ⟨signs.length,word Prod.fst signs ++ word Prod.snd signs⟩) = scaledValue a signs at same
  have evaluated : evaluate a (ExactEvaluator.referencePolynomial
      ⟨signs.length,word Prod.fst signs ++ word Prod.snd signs⟩) = 1 := by
    calc
      _ = evaluate a [(0,1)] := by
        apply evaluate_congr
        intro e
        rw [ExactEvaluator.referencePolynomial_correct,unit]
        simp [coefficient,oneCoefficient]
      _ = 1 := by simp [evaluate,Rat.add_zero]
  rw [evaluated,Rat.mul_one] at same
  exact same.symm


/-- When the loop factor is nonzero, a passing test recovers a value of one. -/
theorem evaluate_of_scaledValue (a : Rat) (ha : a ≠ 0) (nz : loop a ≠ 0)
    (signs : List (Sign × Sign)) (one : scaledValue a signs = loop a) :
    evaluate a (ExactEvaluator.referencePolynomial
      ⟨signs.length,word Prod.fst signs ++ word Prod.snd signs⟩) = 1 := by
  let p := ExactEvaluator.referencePolynomial ⟨signs.length,word Prod.fst signs ++ word Prod.snd signs⟩
  have exactValue : loop a * evaluate a p = scaledValue a signs := scaled_evaluate_two_pass a ha signs
  rw [one] at exactValue
  have zero : loop a * (evaluate a p - 1) = 0 := by
    rw [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg,exactValue,Rat.mul_one]
    grind
  have diff := (Rat.mul_eq_zero.mp zero).resolve_left nz
  grind

end Jones.DoubledPassEvaluation
