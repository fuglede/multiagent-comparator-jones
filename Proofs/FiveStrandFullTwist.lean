import Proofs.FiveStrandLaurentIdentity
import Proofs.FiveStrandTraceAtOne
import Proofs.FiveStrandTwistMoments
import Proofs.BarNatanMarkovFiltration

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
theorem fullTwistInsertion_isKnot_iff (w : BraidWord 4) (m : Int) :
    IsKnot ⟨4,fullTwistInsertion w m⟩ ↔ IsKnot ⟨4,w⟩ := by
  have same (k : Nat) :
      ClosurePermutation.follow ((fullTwistInsertion w m).map Crossing.index) k =
        ClosurePermutation.follow (w.map Crossing.index) k := by
    rw [fullTwistInsertion, List.map_append, ClosurePermutation.follow, List.foldl_append]
    change ClosurePermutation.follow (w.map Crossing.index)
      (ClosurePermutation.follow ((twistPower (twistSign m) m.natAbs).map Crossing.index) k) = _
    rw [twistPower_follow]
  change componentCount ((fullTwistInsertion w m).map fun c => (c.index,.crossed)) = 1 ↔
    componentCount (w.map fun c => (c.index,.crossed)) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount, ClosurePermutation.cycleCount_eq_of_follow_eq same,
    ← ClosurePermutation.componentCount_eq_cycleCount]

/-- Inserting an integral full twist in a knot word preserves knot closure. -/
theorem fullTwistInsertion_isKnot (w : BraidWord 4) (m : Int) (knot : IsKnot ⟨4,w⟩) :
    IsKnot ⟨4,fullTwistInsertion w m⟩ := (fullTwistInsertion_isKnot_iff w m).mpr knot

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

/-- The coefficient of the normalized trace equation after a full twist. -/
theorem unitJones_fullTwist_trace_coefficient (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (m e : Int) (unit : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient) :
    coefficient [(-2,1),(0,1),(2,1)] e +
      coefficient (burauTracePolynomial w) (e-5*m+1) +
      coefficient (burauTracePolynomial w) (e-5*m-1) +
      coefficient (oneThroughTracePolynomial w) (e-8*m) =
        if e = -(writhe w/2+10*m) then 1 else 0 := by
  have eq := congrFun (unitJones_fullTwistTraceShift w knot m unit) e
  simp only [fullTwistTraceShift, burauFullTwistTerm, coefficient_addShift, Int.one_mul,
    show ∀ k, coefficient [] k = 0 from fun _ => rfl, Int.zero_add,
    show ∀ j k : Int, coefficient [(j,1)] k = (if k = j then 1 else 0) by
      intro j k
      simp [coefficient]] at eq
  simpa only [constantTerm, Int.sub_eq_add_neg, Int.neg_neg, Int.add_assoc] using eq

/-- Specialize the unit-Jones full-twist equation to a commutative ring. -/
theorem unitJones_fullTwistTraceConstraintInRing {K : Type} [CommRing K] [Inhabited K]
    (weight : Int → K) (weightZero : weight 0 = 1)
    (weightAdd : ∀ a b, weight (a+b) = weight a*weight b)
    (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) (m : Int)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient) :
    let t := weight 1
    let ti := weight (-1)
    let s := t+ti
    s*s-1+s*(weight (5*m)*standardBurauTrace4 t ti w)+weight (8*m)*oneThroughLaurentTrace t ti w =
      weight (-(writhe w/2+10*m)) := by
  have coefficients := unitJones_fullTwistTraceShift w knot m unit
  have equation := weightedEval_congr weight (congrFun coefficients)
  rw [fullTwistTraceShift, burauFullTwistTerm] at equation
  have inv : weight 1*weight (-1) = 1 := by
    rw [← weightAdd, show (1 + -1 : Int) = 0 by decide, weightZero]
  have two : weight 2 = weight 1*weight 1 := weightAdd 1 1
  have minusTwo : weight (-2) = weight (-1)*weight (-1) := by
    rw [show (-2 : Int) = -1 + -1 by decide, weightAdd]
  simp only [weightedEval_addShift weight weightAdd, weightedEval_nil, Ring.intCast_one, Semiring.one_mul,
    weightedEval_burauTracePolynomial weight weightZero weightAdd,
    weightedEval_oneThroughTracePolynomial weight weightZero weightAdd] at equation
  simp only [constantTerm, weightedEval_cons, weightedEval_nil, Ring.intCast_one, Semiring.one_mul,
    Semiring.add_zero, weightZero, two, minusTwo] at equation
  dsimp only
  grind only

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

private theorem weightedSum_monomial (e : Int) (f : Int → Int) :
    weightedSum [(e,1)] f = f e := by
  simp [weightedSum]

private theorem fullTwist_spacing_le_two (p₁ p₂ : Polynomial) (h m n : Int)
    (first : coefficient (fullTwistTraceShift constantTerm p₁ p₂ m) = coefficient [(-(h+10*m),1)])
    (second : coefficient (fullTwistTraceShift constantTerm p₁ p₂ n) = coefficient [(-(h+10*n),1)]) :
    n-m ≤ 2 := by
  let d := n-m
  by_cases near : n-m ≤ 2
  · exact near
  exfalso
  have large : 3 ≤ d := by omega
  let f (e : Int) : Int := if e % (3*d) = 0 then 1 else 0
  have periodic (e k : Int) : f (e+k*(3*d)) = f e := by
    simp [f, Int.add_mul_emod_self_right]
  have burau : (fun e => f (e+5*m+8*d)) = (fun e => f (e+5*n)) := by
    funext e
    rw [show e+5*m+8*d = (e+5*n)+1*(3*d) by omega, periodic]
  have through : (fun e => f (e+8*m+8*d)) = (fun e => f (e+8*n)) := by
    funext e
    rw [show e+8*m+8*d = e+8*n by omega]
  have rhs : f (-(h+10*m)+8*d) = f (-(h+10*n)) := by
    rw [show -(h+10*m)+8*d = -(h+10*n)+6*(3*d) by omega, periodic]
  have shifted_zero (e : Int) (lower : -2 ≤ e) (upper : e ≤ 2) : f (e+8*d) = 0 := by
    rw [show e+8*d = (2*d+e)+2*(3*d) by omega, periodic]
    have rem := Int.emod_eq_of_lt (by omega : 0 ≤ 2*d+e) (by omega : 2*d+e < 3*d)
    simp [f, rem, show 2*d+e ≠ 0 by omega]
  have fneg : f (-2) = 0 := by
    rw [← periodic (-2) 1, Int.one_mul]
    have rem := Int.emod_eq_of_lt (by omega : 0 ≤ -2+3*d) (by omega : -2+3*d < 3*d)
    simp [f, rem, show -2+3*d ≠ 0 by omega]
  have fzero : f 0 = 1 := by simp [f]
  have fpos : f 2 = 0 := by
    have rem := Int.emod_eq_of_lt (by decide : (0 : Int) ≤ 2) (by omega : 2 < 3*d)
    simp [f, rem]
  have shifted0 : f (8*d) = 0 := by
    simpa only [Int.zero_add] using shifted_zero 0 (by decide) (by decide)
  have c₁ : weightedSum constantTerm (fun e => f (e+8*d)) = 0 := by
    simp [constantTerm, weightedSum, shifted_zero (-2) (by decide) (by decide),
      shifted0, shifted_zero 2 (by decide) (by decide)]
  have c₂ : weightedSum constantTerm f = 1 := by
    simp [constantTerm, weightedSum, fneg, fzero, fpos]
  have fm := weightedSum_congr first (fun e => f (e+8*d))
  have fn := weightedSum_congr second f
  simp only [fullTwistTraceShift, weightedSum_addShift, Int.one_mul, weightedSum_monomial] at fm fn
  rw [c₁, burau, through, rhs] at fm
  rw [c₂] at fn
  omega

private def quarterWeight (e : Int) : Int :=
  if e % 4 = 0 then 1 else if e % 4 = 2 then -1 else 0

private theorem quarterWeight_period (e k : Int) : quarterWeight (e+k*4) = quarterWeight e := by
  simp [quarterWeight, Int.add_mul_emod_self_right]

private theorem quarterWeight_add_two (e : Int) : quarterWeight (e+2) = -quarterWeight e := by
  have cases : e%4 = 0 ∨ e%4 = 1 ∨ e%4 = 2 ∨ e%4 = 3 := by omega
  unfold quarterWeight
  rw [Int.add_emod e 2 4]
  rcases cases with h | h | h | h <;> rw [h] <;> decide

private theorem weightedSum_neg_weight (p : Polynomial) (f : Int → Int) :
    weightedSum p (fun e => -f e) = -weightedSum p f := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, a⟩ := term
    change a*(-f e)+weightedSum p (fun e => -f e) = -(a*f e+weightedSum p f)
    rw [ih, Int.mul_neg, Int.neg_add]

private theorem burauFullTwistTerm_quarterWeight (w : BraidWord 4) (offset : Int) :
    weightedSum (burauFullTwistTerm w) (fun e => quarterWeight (e+offset)) = 0 := by
  rw [burauFullTwistTerm, weightedSum_addShift, weightedSum_addShift]
  simp only [Int.one_mul, show weightedSum [] (fun e => quarterWeight (e+offset)) = 0 from rfl, Int.zero_add]
  have cancel : (fun e => quarterWeight (e+1+offset)) = (fun e => -quarterWeight (e+(-1)+offset)) := by
    funext e
    rw [show e+1+offset = (e+(-1)+offset)+2 by omega, quarterWeight_add_two]
  rw [cancel, weightedSum_neg_weight, Int.add_right_neg]

private theorem fullTwist_spacing_even (w : BraidWord 4) (p₂ : Polynomial) (h m n : Int)
    (first : coefficient (fullTwistTraceShift constantTerm (burauFullTwistTerm w) p₂ m) =
      coefficient [(-(h+10*m),1)])
    (second : coefficient (fullTwistTraceShift constantTerm (burauFullTwistTerm w) p₂ n) =
      coefficient [(-(h+10*n),1)]) : (n-m) % 2 = 0 := by
  let f (e : Int) : Int := quarterWeight (e+h+10*m)
  have fm := weightedSum_congr first f
  have fn := weightedSum_congr second f
  simp only [fullTwistTraceShift, weightedSum_addShift, Int.one_mul, weightedSum_monomial] at fm fn
  have zeroBurau (a : Int) : weightedSum (burauFullTwistTerm w) (fun e => f (e+5*a)) = 0 := by
    have fshift : (fun e => f (e+5*a)) = (fun e => quarterWeight (e+(5*a+h+10*m))) := by
      funext e
      dsimp [f]
      rw [show e+5*a+h+10*m = e+(5*a+h+10*m) by omega]
    rw [fshift, burauFullTwistTerm_quarterWeight]
  have through : (fun e => f (e+8*m)) = (fun e => f (e+8*n)) := by
    funext e
    dsimp [f]
    rw [show e+8*m+h+10*m = (e+8*n+h+10*m)+(2*(m-n))*4 by omega, quarterWeight_period]
  have fmR : f (-(h+10*m)) = 1 := by
    dsimp [f]
    rw [show -(h+10*m)+h+10*m = 0 by omega]
    rfl
  rw [zeroBurau, through, fmR] at fm
  rw [zeroBurau] at fn
  have fnR : f (-(h+10*n)) = 1 := by omega
  by_cases even : (n-m) % 2 = 0
  · exact even
  exfalso
  dsimp [f] at fnR
  rw [show -(h+10*n)+h+10*m = 2+(-5*((n-m)/2)-3)*4 by omega,
    quarterWeight_period] at fnR
  exact (by decide : quarterWeight 2 ≠ 1) fnR

/-- If two distinct integral full-twist insertions into a five-strand knot
both have unit Jones polynomial, their counts differ by exactly two. -/
theorem unitJones_fullTwistInsertion_spacing (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (m n : Int) (ordered : m < n)
    (first : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨4,fullTwistInsertion w n⟩ = oneCoefficient) : n = m+2 := by
  have fm := unitJones_fullTwistTraceShift w knot m first
  have fn := unitJones_fullTwistTraceShift w knot n second
  have bound := fullTwist_spacing_le_two _ _ _ _ _ fm fn
  have even := fullTwist_spacing_even w _ _ _ _ fm fn
  omega

private theorem forced_burauTrace (t ti b c r : Rat) (reciprocal : t*ti = 1)
    (factor : (t^16-t^10)*(t+ti) ≠ 0)
    (initial : (t+ti)*(t+ti)-1+(t+ti)*b+c = r)
    (twisted : (t+ti)*(t+ti)-1+(t+ti)*t^10*b+t^16*c = ti^20*r) :
    b = -ti^11*(1+t^4+t^8+t^12)+r*ti^29*(1-t^2+t^4)*(1+t^12+t^24) := by
  let a := (t+ti)*(t+ti)-1
  let s := t+ti
  let candidate := -ti^11*(1+t^4+t^8+t^12)+r*ti^29*(1-t^2+t^4)*(1+t^12+t^24)
  have el : (t^16-t^10)*s*b = (1-t^16)*a+(t^16-ti^20)*r := by
    clear factor reciprocal
    change a+s*b+c = r at initial
    change a+s*t^10*b+t^16*c = ti^20*r at twisted
    have ceq : c = r-a-s*b := by grind only
    rw [ceq] at twisted
    clear initial ceq
    grind only
  have value : (t^16-t^10)*s*candidate = (1-t^16)*a+(t^16-ti^20)*r := by
    clear factor initial twisted el
    dsimp only [s, a, candidate]
    grind only
  have eq : ((t^16-t^10)*s)*(b-candidate) = 0 := by
    clear reciprocal factor initial twisted
    have e := el.trans value.symm
    clear el value
    grind only
  have diff := (Field.of_mul_eq_zero eq).resolve_left factor
  clear reciprocal factor initial twisted el value eq
  grind only

/-- At every rational parameter where the two trace equations are independent,
two unit-Jones full twists determine the reduced Burau trace of the first knot. -/
theorem standardBurauTrace4_of_unitJones_twist_pair (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (m n : Int) (ordered : m < n)
    (first : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨4,fullTwistInsertion w n⟩ = oneCoefficient)
    (t : Rat) (ht : t ≠ 0) (h6 : t^6 ≠ 1) :
    let ti := t⁻¹
    let r := t^(-(writhe w/2+10*m))
    standardBurauTrace4 t ti (fullTwistInsertion w m) =
      -ti^11*(1+t^4+t^8+t^12)+r*ti^29*(1-t^2+t^4)*(1+t^12+t^24) := by
  have spacing := unitJones_fullTwistInsertion_spacing w knot m n ordered first second
  subst n
  let ti := t⁻¹
  let r := t^(-(writhe w/2+10*m))
  let b := standardBurauTrace4 t ti (fullTwistInsertion w m)
  let c := oneThroughLaurentTrace t ti (fullTwistInsertion w m)
  let s := t+ti
  have reciprocal : t*ti = 1 := Rat.mul_inv_cancel t ht
  have bShift : standardBurauTrace4 t ti (fullTwistInsertion w (m+2)) = t^10*b := by
    change standardBurauTrace4 t t⁻¹ (fullTwistInsertion w (m+2)) =
      t^10 * standardBurauTrace4 t t⁻¹ (fullTwistInsertion w m)
    rw [standardBurauTrace4_fullTwistInsertion t ht, standardBurauTrace4_fullTwistInsertion t ht,
      show 5*(m+2) = 10 + 5*m by omega, Rat.zpow_add ht]
    rw [Rat.mul_assoc]
    rfl
  have cShift : oneThroughLaurentTrace t ti (fullTwistInsertion w (m+2)) = t^16*c := by
    change oneThroughLaurentTrace t t⁻¹ (fullTwistInsertion w (m+2)) =
      t^16 * oneThroughLaurentTrace t t⁻¹ (fullTwistInsertion w m)
    rw [oneThroughLaurentTrace_fullTwistInsertion t ht, oneThroughLaurentTrace_fullTwistInsertion t ht,
      show 8*(m+2) = 16 + 8*m by omega, Rat.zpow_add ht]
    rw [Rat.mul_assoc]
    rfl
  have base := unitJones_traceConstraintAtBurau t ht _ (fullTwistInsertion_isKnot w m knot) first
  have next := unitJones_traceConstraintAtBurau t ht _ (fullTwistInsertion_isKnot w (m+2) knot) second
  change s*s-1+s*b+c = _ at base
  change s*s-1+s*standardBurauTrace4 t ti (fullTwistInsertion w (m+2))+
    oneThroughLaurentTrace t ti (fullTwistInsertion w (m+2)) = _ at next
  rw [writhe_fullTwistInsertion, show (writhe w+20*m)/2 = writhe w/2+10*m by omega] at base
  rw [bShift, cShift, writhe_fullTwistInsertion,
    show -((writhe w+20*(m+2))/2) = -20 + -(writhe w/2+10*m) by omega, Rat.zpow_add ht] at next
  have tiPower : t^(-20 : Int) = ti^20 := by
    rw [show (-20 : Int) = -(20 : Int) by rfl, Rat.zpow_neg]
    change (t^20)⁻¹ = ti^20
    exact Field.inv_pow t 20
  rw [tiPower, ← Rat.mul_assoc s] at next
  have prod : t^10 * ti^10 = 1 := by rw [← CommSemiring.mul_pow, reciprocal, Semiring.one_pow]
  have t10 : t^10 ≠ 0 := by
    intro zero
    simp [zero, Rat.zero_mul] at prod
  have polynomialFactor : t^16-t^10 = (t^6-1)*t^10 := by
    rw [show (16 : Nat) = 6+10 by decide, Semiring.pow_add]
    grind only
  have quadratic : 0 ≤ t*t := by
    by_cases nonnegative : 0 ≤ t
    · exact Rat.mul_nonneg nonnegative nonnegative
    · have hneg : 0 ≤ -t := by grind
      have sq := Rat.mul_nonneg hneg hneg
      grind
  have sNonzero : s ≠ 0 := by
    intro zero
    have times := congrArg (fun a : Rat => t*a) zero
    dsimp only [s] at times
    have eq : t*t = -1 := by grind only
    grind
  have factor : (t^16-t^10)*s ≠ 0 := by
    rw [polynomialFactor]
    intro zero
    have p := (Field.of_mul_eq_zero zero).resolve_right sNonzero
    have q := (Field.of_mul_eq_zero p).resolve_right t10
    exact h6 (by grind only)
  exact forced_burauTrace t ti b c r reciprocal factor base next

/-- Two distinct unit-Jones full-twist insertions force a nontrivial unit-Jones knot. -/
theorem not_isUnknot_of_unitJones_twist_pair (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (m n : Int) (ordered : m < n)
    (first : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨4,fullTwistInsertion w n⟩ = oneCoefficient) :
    ¬ IsUnknot ⟨4,fullTwistInsertion w m⟩ ∨ ¬ IsUnknot ⟨4,fullTwistInsertion w n⟩ := by
  by_cases unknot : IsUnknot ⟨4,fullTwistInsertion w m⟩
  · apply Or.inr
    intro nextUnknot
    have low := (Khovanov.Reduction.writhe_bounds_of_isUnknot unknot).1
    have high := (Khovanov.Reduction.writhe_bounds_of_isUnknot nextUnknot).2
    change -4 ≤ writhe (fullTwistInsertion w m) at low
    change writhe (fullTwistInsertion w n) ≤ 4 at high
    rw [writhe_fullTwistInsertion] at low high
    have spacing := unitJones_fullTwistInsertion_spacing w knot m n ordered first second
    omega
  · exact Or.inl unknot

open ArtinWord (ofWord)

private def crossing (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def rotation : BraidWord 4 := [crossing 0, crossing 1, crossing 2, crossing 3]

private theorem rotation_zero : ArtinEq (rotation ++ [crossing 0]) ([crossing 1] ++ rotation) := by
  have move1 : ArtinEq [crossing 0, crossing 3] [crossing 3, crossing 0] := .ofStep (.commute 0 3 (by decide))
  have move2 : ArtinEq [crossing 0, crossing 2] [crossing 2, crossing 0] := .ofStep (.commute 0 2 (by decide))
  have move3 : ArtinEq [crossing 0, crossing 1, crossing 0] [crossing 1, crossing 0, crossing 1] :=
    .ofStep (.braid 0 1 (by decide))
  exact (move1.symm.context [crossing 0, crossing 1, crossing 2] []).trans
    ((move2.symm.context [crossing 0, crossing 1] [crossing 3]).trans (move3.context [] [crossing 2, crossing 3]))

private theorem rotation_one : ArtinEq (rotation ++ [crossing 1]) ([crossing 2] ++ rotation) := by
  have move1 : ArtinEq [crossing 1, crossing 3] [crossing 3, crossing 1] := .ofStep (.commute 1 3 (by decide))
  have move2 : ArtinEq [crossing 1, crossing 2, crossing 1] [crossing 2, crossing 1, crossing 2] :=
    .ofStep (.braid 1 2 (by decide))
  have move3 : ArtinEq [crossing 0, crossing 2] [crossing 2, crossing 0] := .ofStep (.commute 0 2 (by decide))
  exact (move1.symm.context [crossing 0, crossing 1, crossing 2] []).trans
    ((move2.context [crossing 0] [crossing 3]).trans (move3.context [] [crossing 1, crossing 2, crossing 3]))

private theorem rotation_two : ArtinEq (rotation ++ [crossing 2]) ([crossing 3] ++ rotation) := by
  have move1 : ArtinEq [crossing 2, crossing 3, crossing 2] [crossing 3, crossing 2, crossing 3] :=
    .ofStep (.braid 2 3 (by decide))
  have move2 : ArtinEq [crossing 1, crossing 3] [crossing 3, crossing 1] := .ofStep (.commute 1 3 (by decide))
  have move3 : ArtinEq [crossing 0, crossing 3] [crossing 3, crossing 0] := .ofStep (.commute 0 3 (by decide))
  exact (move1.context [crossing 0, crossing 1] []).trans
    ((move2.context [crossing 0] [crossing 2, crossing 3]).trans (move3.context [] [crossing 1, crossing 2, crossing 3]))

private theorem rotation_three : ArtinEq (rotation ++ rotation ++ [crossing 3]) ([crossing 0] ++ rotation ++ rotation) := by
  exact ((rotation_zero.context [crossing 0] [crossing 1, crossing 2, crossing 3]).trans
    ((rotation_one.context [crossing 0, crossing 1] [crossing 2, crossing 3]).trans
      (rotation_two.context [crossing 0, crossing 1, crossing 2] [crossing 3]))).symm

private abbrev D : ArtinWord 4 := ofWord rotation
private abbrev g (i : Fin 4) : ArtinWord 4 := ofWord [crossing i]
private abbrev T : ArtinWord 4 := ofWord (fiveStrandFullTwist .positive)

private theorem rotate_zero : D*g 0 = g 1*D := ArtinWord.ofWord_eq_iff.mpr rotation_zero
private theorem rotate_one : D*g 1 = g 2*D := ArtinWord.ofWord_eq_iff.mpr rotation_one
private theorem rotate_two : D*g 2 = g 3*D := ArtinWord.ofWord_eq_iff.mpr rotation_two
private theorem rotate_three : (D*D)*g 3 = (g 0*D)*D := ArtinWord.ofWord_eq_iff.mpr rotation_three

private theorem fullTwist_rotation_form : T = D*(D*(D*(D*D))) := rfl

private theorem fullTwist_central_zero : T*g 0 = g 0*T := by
  rw [fullTwist_rotation_form]
  calc
    _ = D*(D*(D*(D*(D*g 0)))) := by simp only [ArtinWord.mul_assoc]
    _ = D*(D*(D*((D*g 1)*D))) := by rw [rotate_zero, ArtinWord.mul_assoc]
    _ = D*(D*(((D*g 2)*D)*D)) := by rw [rotate_one]; simp only [ArtinWord.mul_assoc]
    _ = (((D*D)*g 3)*D)*D*D := by rw [rotate_two]; simp only [ArtinWord.mul_assoc]
    _ = _ := by rw [rotate_three]; simp only [ArtinWord.mul_assoc]

private theorem artin_mul_right_cancel {a b d : ArtinWord 4} (eq : a*d = b*d) : a = b := by
  have h := congrArg (· * d⁻¹) eq
  simpa only [ArtinWord.mul_assoc, ArtinWord.mul_inv, ArtinWord.mul_one] using h

private theorem central_next {a b : ArtinWord 4} (slide : D*a = b*D) (central : T*a = a*T) :
    T*b = b*T := by
  apply artin_mul_right_cancel (d := D)
  have commute : T*D = D*T := by rw [fullTwist_rotation_form]; simp only [ArtinWord.mul_assoc]
  calc
    _ = T*(D*a) := by rw [ArtinWord.mul_assoc, ← slide]
    _ = D*(a*T) := by rw [← ArtinWord.mul_assoc, commute, ArtinWord.mul_assoc, central]
    _ = _ := by
      rw [← ArtinWord.mul_assoc, slide, ArtinWord.mul_assoc, ← commute, ← ArtinWord.mul_assoc]

private theorem fullTwist_positive_commutes (i : Fin 4) : T*g i = g i*T := by
  have one := central_next rotate_zero fullTwist_central_zero
  have two := central_next rotate_one one
  have three := central_next rotate_two two
  rcases fin_four i with rfl | rfl | rfl | rfl
  · exact fullTwist_central_zero
  · exact one
  · exact two
  · exact three

private theorem artin_commute_inverse {a b : ArtinWord 4} (h : a*b = b*a) : a*b⁻¹ = b⁻¹*a := by
  apply artin_mul_right_cancel (d := b)
  rw [ArtinWord.mul_assoc, ArtinWord.inv_mul, ArtinWord.mul_one,
    ArtinWord.mul_assoc, h, ← ArtinWord.mul_assoc, ArtinWord.inv_mul, ArtinWord.one_mul]

private theorem fullTwist_commutes_generator (i : Fin 4) (s : Sign) :
    T*ArtinWord.generator i s = ArtinWord.generator i s*T := by
  cases s with
  | positive => exact fullTwist_positive_commutes i
  | negative => exact artin_commute_inverse (fullTwist_positive_commutes i)

private theorem positive_fullTwist_commutes_word (w : BraidWord 4) :
    T*ofWord w = ofWord w*T := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [ArtinWord.ofWord_cons, ← ArtinWord.mul_assoc, fullTwist_commutes_generator,
      ArtinWord.mul_assoc, ih, ← ArtinWord.mul_assoc]

/-- The signed full twist commutes with every fixed-width Artin word. -/
theorem fiveStrandFullTwist_central (s : Sign) (w : BraidWord 4) :
    ArtinEq (fiveStrandFullTwist s ++ w) (w ++ fiveStrandFullTwist s) := by
  apply ArtinWord.ofWord_eq_iff.mp
  rw [ArtinWord.ofWord_append, ArtinWord.ofWord_append]
  cases s with
  | positive => exact positive_fullTwist_commutes_word w
  | negative => exact (artin_commute_inverse (positive_fullTwist_commutes_word w).symm).symm

private theorem twistPower_eq_replicate (s : Sign) (n : Nat) :
    twistPower s n = (List.replicate n (fiveStrandFullTwist s)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [twistPower, List.replicate_succ, List.flatten_cons, ih]

private theorem flatten_replicate_add {n} (w : BraidWord n) (p q : Nat) :
    (List.replicate (p+q) w).flatten = (List.replicate p w).flatten ++ (List.replicate q w).flatten := by
  induction p with
  | zero => simp
  | succ p ih => simp only [Nat.succ_add, List.replicate_succ, List.flatten_cons, ih, List.append_assoc]

private theorem flatten_replicate_mul {n} (w : BraidWord n) (p q : Nat) :
    (List.replicate (p*q) w).flatten = (List.replicate p (List.replicate q w).flatten).flatten := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, Nat.add_comm (p*q), flatten_replicate_add, ih, List.replicate_succ, List.flatten_cons]

private theorem twistPower_commutes_word (s : Sign) (d : Nat) (w : BraidWord 4) :
    ofWord (twistPower s d)*ofWord w = ofWord w*ofWord (twistPower s d) := by
  have central : ofWord (fiveStrandFullTwist s)*ofWord w = ofWord w*ofWord (fiveStrandFullTwist s) :=
    ArtinWord.ofWord_eq_iff.mpr (fiveStrandFullTwist_central s w)
  induction d with
  | zero => simp [twistPower]
  | succ d ih =>
    simp only [twistPower, ArtinWord.ofWord_append]
    rw [ArtinWord.mul_assoc, ih, ← ArtinWord.mul_assoc, central, ArtinWord.mul_assoc]

private theorem ofWord_power_append (u v : BraidWord 4) (d : Nat)
    (commute : ofWord v*ofWord u = ofWord u*ofWord v) :
    ofWord (List.replicate d (u++v)).flatten =
      ofWord (List.replicate d u).flatten * ofWord (List.replicate d v).flatten := by
  have move (d : Nat) : ofWord v * ofWord (List.replicate d u).flatten =
      ofWord (List.replicate d u).flatten * ofWord v := by
    induction d with
    | zero => simp
    | succ d ih =>
      simp only [List.replicate_succ, List.flatten_cons, ArtinWord.ofWord_append]
      rw [← ArtinWord.mul_assoc, commute, ArtinWord.mul_assoc, ih, ← ArtinWord.mul_assoc]
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [List.replicate_succ, List.flatten_cons, ArtinWord.ofWord_append, ih]
    rw [ArtinWord.mul_assoc, ← ArtinWord.mul_assoc (ofWord v), move]
    simp only [ArtinWord.mul_assoc]

/-- A common positive factor of the twist count and power exponent exhibits
an integral full twist of a five-strand power as a power in the Artin quotient. -/
theorem fullTwistInsertion_power_split (w : BraidWord 4) (d k : Nat) (m : Int) (positive : 0 < d) :
    ArtinEq (fullTwistInsertion (List.replicate (d*k) w).flatten ((d : Int)*m))
      (List.replicate d (fullTwistInsertion (List.replicate k w).flatten m)).flatten := by
  have sign : twistSign ((d : Int)*m) = twistSign m := by
    unfold twistSign
    have dp : 0 < (d : Int) := by omega
    by_cases hn : m < 0
    · simp [hn, Int.mul_neg_of_pos_of_neg dp hn]
    · have hp : 0 ≤ (d : Int)*m := Int.mul_nonneg (by omega) (by omega)
      simp [hn, show ¬ (d : Int)*m < 0 by omega]
  let u := twistPower (twistSign m) m.natAbs
  let v := (List.replicate k w).flatten
  have size : ((d : Int)*m).natAbs = d*m.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have twistPrefix : twistPower (twistSign ((d : Int)*m)) ((d : Int)*m).natAbs = (List.replicate d u).flatten := by
    rw [sign, size, twistPower_eq_replicate, flatten_replicate_mul]
    rw [show u = (List.replicate m.natAbs (fiveStrandFullTwist (twistSign m))).flatten from
      twistPower_eq_replicate _ _]
  apply ArtinWord.ofWord_eq_iff.mp
  rw [fullTwistInsertion, twistPrefix, flatten_replicate_mul, ArtinWord.ofWord_append]
  change ofWord (List.replicate d u).flatten * ofWord (List.replicate d v).flatten =
    ofWord (List.replicate d (u++v)).flatten
  exact (ofWord_power_append u v d (twistPower_commutes_word _ _ _).symm).symm

end Jones.TL₅
