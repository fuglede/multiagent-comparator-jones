import Proofs.FiveStrandLaurentIdentity
import Proofs.FiveStrandTraceAtOne
import Proofs.FiveStrandTwistMoments

/-! Integer full twists of a fixed five-strand knot word. -/

namespace Jones.TL₅

open SparseLaurent Lean.Grind

private def twistPower (s : Sign) : Nat → BraidWord 4
  | 0 => []
  | n+1 => fiveStrandFullTwist s ++ twistPower s n

private def twistSign (k : Int) : Sign := if k < 0 then .negative else .positive

private theorem twistSign_degree (k : Int) : (twistSign k).exponent*(k.natAbs : Int) = k := by
  cases k with
  | ofNat n =>
    have nonneg : ¬ (n : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg n)
    simp [twistSign, nonneg, Sign.exponent]
  | negSucc n =>
    have neg : Int.negSucc n < 0 := by omega
    simp [twistSign, neg, Sign.exponent]
    omega

/-- Prepend an integral power of the full twist. -/
def fullTwistInsertion (w : BraidWord 4) (m : Int) : BraidWord 4 :=
  twistPower (twistSign m) m.natAbs ++ w

private theorem writhe_append (u v : BraidWord 4) : writhe (u ++ v) = writhe u + writhe v := by
  simp [writhe, List.map_append, List.sum_append]

private theorem writhe_twistPower (s : Sign) (n : Nat) :
    writhe (twistPower s n) = 20*(s.exponent*(n : Int)) := by
  induction n with
  | zero => simp [twistPower, writhe]
  | succ n ih =>
    rw [twistPower, writhe_append, fiveStrandFullTwist_writhe, ih, Int.natCast_succ]
    grind only

theorem writhe_fullTwistInsertion (w : BraidWord 4) (m : Int) :
    writhe (fullTwistInsertion w m) = writhe w+20*m := by
  rw [fullTwistInsertion, writhe_append, writhe_twistPower, twistSign_degree, Int.add_comm]

private theorem burau_append (t ti : Rat) (u v : BraidWord 4) (x : Column4 Rat) :
    burauWord4 t ti (u ++ v) x = burauWord4 t ti u (burauWord4 t ti v x) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, burauWord4, ih]

private theorem burauWord_sum4 (t ti : Rat) (w : BraidWord 4)
    (u : Fin 4 → Column4 Rat) (z : Column4 Rat) (j : Fin 4) :
    burauWord4 t ti w (fun x => sum4 (fun i => z i*u i x)) j =
      sum4 (fun i => z i*burauWord4 t ti w (u i) j) := by
  induction w generalizing j with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨index,sign⟩ := c
    have repeated : burauWord4 t ti w (fun x => sum4 (fun i => z i*u i x)) =
        fun x => sum4 (fun i => z i*burauWord4 t ti w (u i) x) := funext ih
    simp only [burauWord4]
    rw [repeated]
    rcases fin_four index with rfl | rfl | rfl | rfl <;>
      rcases fin_four j with rfl | rfl | rfl | rfl <;> cases sign <;>
      simp [burauGenerator4, sum4] <;> grind only

private theorem burau_fullTwist (t : Rat) (ht : t ≠ 0) (s : Sign) (u : Column4 Rat) (j : Fin 4) :
    burauWord4 t t⁻¹ (fiveStrandFullTwist s) u j = t^(5*s.exponent)*u j := by
  have supportedSum (i : Fin 4) : sum4 (fun k => u k*supported k 1 i) = u i := by
    rcases fin_four i with rfl | rfl | rfl | rfl <;> simp [sum4,supported] <;> grind only
  calc
    _ = burauWord4 t t⁻¹ (fiveStrandFullTwist s)
        (fun i => sum4 (fun k => u k*supported k 1 i)) j := by simp only [supportedSum]
    _ = sum4 (fun k => u k*(t^(5*s.exponent)*supported k 1 j)) := by
      rw [burauWord_sum4]
      simp only [burauWord4_fullTwist_basis t ht]
    _ = t^(5*s.exponent)*sum4 (fun k => u k*supported k 1 j) := by
      simp only [sum4]
      grind only
    _ = _ := by rw [supportedSum]

private theorem burau_twistPower (t : Rat) (ht : t ≠ 0) (s : Sign) (n : Nat)
    (u : Column4 Rat) (j : Fin 4) :
    burauWord4 t t⁻¹ (twistPower s n) u j = t^(5*(s.exponent*(n : Int)))*u j := by
  induction n with
  | zero => simp [twistPower, burauWord4, Rat.zpow_zero, Rat.one_mul]
  | succ n ih =>
    rw [twistPower, burau_append, burau_fullTwist t ht, ih, ← Rat.mul_assoc, ← Rat.zpow_add ht]
    congr 2
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    grind only

private theorem oneThrough_append (t ti : Rat) (u : Array Rat) (p q : BraidWord 4) :
    oneThroughLaurentApplyRow t ti u (p ++ q) =
      oneThroughLaurentApplyRow t ti (oneThroughLaurentApplyRow t ti u p) q := by
  simp only [oneThroughLaurentApplyRow, List.foldl_append]

private theorem oneThrough_twistPower (t : Rat) (ht : t ≠ 0) (s : Sign) (n : Nat) (i j : Fin 5) :
    (oneThroughLaurentApplyRow t t⁻¹ (oneThroughBasisRow i) (twistPower s n))[j.val]! =
      t^(8*(s.exponent*(n : Int)))*((oneThroughBasisRow (K := Rat) i)[j.val]!) := by
  induction n with
  | zero => simp [twistPower, oneThroughLaurentApplyRow, Rat.zpow_zero, Rat.one_mul]
  | succ n ih =>
    rw [twistPower, oneThrough_append, laurentApplyRow_scale t t⁻¹ (t^(8*s.exponent)) _ _
      _ (oneThroughLaurent_fullTwist_basis t ht s i), ih, ← Rat.mul_assoc, ← Rat.zpow_add ht]
    congr 2
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    grind only

/-- The reduced Burau trace scales by `t^(5*m)` after an integral twist. -/
theorem standardBurauTrace4_fullTwistInsertion (t : Rat) (ht : t ≠ 0) (w : BraidWord 4) (m : Int) :
    standardBurauTrace4 t t⁻¹ (fullTwistInsertion w m) = t^(5*m)*standardBurauTrace4 t t⁻¹ w := by
  simp only [standardBurauTrace4, fullTwistInsertion, burau_append, burau_twistPower t ht,
    twistSign_degree, sum4]
  grind only

private theorem sum_scale {α : Type} (p : α → Rat) (s : Rat) (xs : List α) :
    (xs.map (fun x => s*p x)).sum = s*(xs.map p).sum := by
  induction xs with
  | nil => simp [Rat.mul_zero]
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind only

/-- The five-dimensional trace scales by `t^(8*m)` after an integral twist. -/
theorem oneThroughLaurentTrace_fullTwistInsertion (t : Rat) (ht : t ≠ 0) (w : BraidWord 4) (m : Int) :
    oneThroughLaurentTrace t t⁻¹ (fullTwistInsertion w m) =
      t^(8*m)*oneThroughLaurentTrace t t⁻¹ w := by
  unfold oneThroughLaurentTrace fullTwistInsertion
  rw [← sum_scale]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [oneThrough_append, laurentApplyRow_scale t t⁻¹ (t^(8*((twistSign m).exponent*(m.natAbs : Int)))) _ _
    _ (oneThrough_twistPower t ht (twistSign m) m.natAbs i), twistSign_degree]

private theorem follow_outside (indices : List (Fin 4)) (k : Nat) (outside : 5 ≤ k) :
    ClosurePermutation.follow indices k = k := by
  induction indices generalizing k with
  | nil => rfl
  | cons i indices ih =>
    have below := i.isLt
    have swap : ClosurePermutation.swap i.val k = k := by
      simp [ClosurePermutation.swap, show k ≠ i.val by omega, show k ≠ i.val+1 by omega]
    change ClosurePermutation.follow indices (ClosurePermutation.swap i.val k) = k
    rw [swap, ih k outside]

private theorem fullTwist_follow (s : Sign) (k : Nat) :
    ClosurePermutation.follow ((fiveStrandFullTwist s).map Crossing.index) k = k := by
  by_cases inside : k < 5
  · have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    cases s <;> rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · exact follow_outside _ _ (by omega)

private theorem twistPower_follow (s : Sign) (n k : Nat) :
    ClosurePermutation.follow ((twistPower s n).map Crossing.index) k = k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [twistPower, List.map_append, ClosurePermutation.follow, List.foldl_append]
    change ClosurePermutation.follow ((twistPower s n).map Crossing.index)
      (ClosurePermutation.follow ((fiveStrandFullTwist s).map Crossing.index) k) = k
    rw [fullTwist_follow, ih]

/-- Every integral full twist preserves the knot closure condition. -/
theorem fullTwistInsertion_isKnot (w : BraidWord 4) (m : Int) (knot : IsKnot ⟨4,w⟩) :
    IsKnot ⟨4,fullTwistInsertion w m⟩ := by
  have same (k : Nat) :
      ClosurePermutation.follow ((fullTwistInsertion w m).map Crossing.index) k =
        ClosurePermutation.follow (w.map Crossing.index) k := by
    rw [fullTwistInsertion, List.map_append, ClosurePermutation.follow, List.foldl_append]
    change ClosurePermutation.follow (w.map Crossing.index)
      (ClosurePermutation.follow ((twistPower (twistSign m) m.natAbs).map Crossing.index) k) = _
    rw [twistPower_follow]
  change componentCount ((fullTwistInsertion w m).map fun c => (c.index,.crossed)) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount, ClosurePermutation.cycleCount_eq_of_follow_eq same,
    ← ClosurePermutation.componentCount_eq_cycleCount]
  exact knot

private def constantTerm : Polynomial := [(-2,1),(0,1),(2,1)]

/-- The reduced Burau trace multiplied by the loop-normalized block weight. -/
def burauFullTwistTerm (w : BraidWord 4) : Polynomial :=
  addShift (addShift [] (burauTracePolynomial w) (-1) 1) (burauTracePolynomial w) 1 1

private theorem evaluate_constantTerm (t : Rat) (ht : t ≠ 0) :
    evaluate t constantTerm = (t+t⁻¹)*(t+t⁻¹)-1 := by
  have inverse := Rat.mul_inv_cancel _ ht
  have minus : t^(-2 : Int) = t⁻¹*t⁻¹ := by
    rw [show (-2 : Int) = -1 + -1 by decide, Rat.zpow_add ht, Field.zpow_neg_one]
  have plus : t^(2 : Int) = t*t := by
    rw [show (2 : Int) = 1 + 1 by decide, Rat.zpow_add ht, Rat.zpow_one]
  simp only [constantTerm, evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.intCast_one, Rat.one_mul, minus, plus, Rat.zpow_zero, Rat.add_zero]
  grind only

private theorem evaluate_burauTerm (t : Rat) (ht : t ≠ 0) (w : BraidWord 4) :
    evaluate t (burauFullTwistTerm w) = (t+t⁻¹)*standardBurauTrace4 t t⁻¹ w := by
  rw [burauFullTwistTerm, evaluate_addShift _ ht, evaluate_addShift _ ht, evaluate_burauTracePolynomial t ht]
  simp only [Field.zpow_neg_one, Rat.zpow_one, Rat.intCast_one, Rat.one_mul,
    show evaluate t [] = 0 from rfl, Rat.zero_add]
  grind only


private theorem fullTwistInsertion_coefficients (w : BraidWord 4) (m : Int) :
    coefficient (reducedTracePolynomial (fullTwistInsertion w m)) =
      coefficient (fullTwistTraceShift constantTerm (burauFullTwistTerm w) (oneThroughTracePolynomial w) m) := by
  apply coefficient_eq_of_evaluations
  intro t ht
  rw [evaluate_reducedTracePolynomial t ht, standardBurauTrace4_fullTwistInsertion t ht,
    oneThroughLaurentTrace_fullTwistInsertion t ht, fullTwistTraceShift,
    evaluate_addShift _ ht, evaluate_addShift _ ht, evaluate_constantTerm t ht,
    evaluate_burauTerm t ht, evaluate_oneThroughTracePolynomial t ht]
  simp only [Rat.intCast_one, Rat.one_mul]
  grind only

private theorem burauTerm_valueAtOne (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) :
    valueAtOne (burauFullTwistTerm w) = -2 := by
  apply Rat.intCast_inj.mp
  rw [← evaluate_one_eq_valueAtOne, evaluate_burauTerm 1 (by decide),
    show (1 : Rat)⁻¹ = 1 by decide +kernel, standardBurauTrace4_atOne_of_knot w knot]
  decide +kernel

private theorem throughTerm_valueAtOne (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) :
    valueAtOne (oneThroughTracePolynomial w) = 0 := by
  apply Rat.intCast_inj.mp
  have trace := fiveBlockTrace_eq_oneThroughLaurentTrace 1 (by decide) w
  rw [fiveBlockTrace_atOne_of_knot w knot,
    show (1 : Rat)^(-4 : Int) = 1 by decide +kernel,
    show (1 : Rat)^(4 : Int) = 1 by decide +kernel] at trace
  rw [← evaluate_one_eq_valueAtOne, evaluate_oneThroughTracePolynomial 1 (by decide),
    show (1 : Rat)⁻¹ = 1 by decide +kernel]
  exact trace.symm

private theorem unitJones_fullTwistTraceShift (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) (m : Int)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient) :
    coefficient (fullTwistTraceShift constantTerm (burauFullTwistTerm w) (oneThroughTracePolynomial w) m) =
      coefficient [(-(writhe w/2+10*m),1)] := by
  rw [← fullTwistInsertion_coefficients]
  have equation := unitJones_reducedTracePolynomial _ (fullTwistInsertion_isKnot w m knot) unit
  rw [writhe_fullTwistInsertion, show (writhe w+20*m)/2 = writhe w/2+10*m by omega] at equation
  exact equation

/-- Two distinct unit-Jones twist counts have a prescribed sum in terms
of the block first moments and the base writhe. -/
theorem sum_of_unitJones_fullTwistInsertions (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (m n : Int) (different : m ≠ n)
    (first : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨4,fullTwistInsertion w n⟩ = oneCoefficient) :
    150*(m+n) = 10*firstMoment (burauFullTwistTerm w)+16*firstMoment (oneThroughTracePolynomial w)-20*(writhe w/2) :=
  sum_of_distinct_fullTwist_trace_solutions _ _ _ _ m n (burauTerm_valueAtOne w knot)
    (throughTerm_valueAtOne w knot) different
    (unitJones_fullTwistTraceShift w knot m first) (unitJones_fullTwistTraceShift w knot n second)

/-- At most two integral full-twist insertions into a fixed five-strand
knot have unit Jones polynomial. -/
theorem fullTwistInsertions_at_most_two_unitJones (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (m n k : Int) (mn : m ≠ n) (mk : m ≠ k) (nk : n ≠ k)
    (first : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨4,fullTwistInsertion w n⟩ = oneCoefficient)
    (third : jonesCoefficient ⟨4,fullTwistInsertion w k⟩ = oneCoefficient) : False := by
  have a := sum_of_unitJones_fullTwistInsertions w knot m n mn first second
  have b := sum_of_unitJones_fullTwistInsertions w knot m k mk first third
  exact nk (by omega)

end Jones.TL₅
