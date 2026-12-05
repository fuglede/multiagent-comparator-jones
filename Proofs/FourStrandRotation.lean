import Proofs.FourStrandUnitConstraints

namespace Jones.TL₄

open SparseLaurent

private abbrev left : Crossing 3 := ⟨0, .positive⟩
private abbrev middle : Crossing 3 := ⟨1, .positive⟩
private abbrev right : Crossing 3 := ⟨2, .positive⟩

private def rotation : BraidWord 3 := [left, middle, right]
private def fullTwist : BraidWord 3 := rotation ++ (rotation ++ (rotation ++ rotation))

/-- Prepend the given number of positive full twists to a four-strand word. -/
def addPositiveFullTwists : Nat → BraidWord 3 → BraidWord 3
  | 0, w => w
  | m + 1, w => fullTwist ++ addPositiveFullTwists m w

/-- The positive four-strand torus braid with 4m+1 rotations. -/
def positiveRotationTorusWord (m : Nat) : BraidWord 3 := addPositiveFullTwists m rotation

private theorem length_addPositiveFullTwists (m : Nat) (w : BraidWord 3) :
    (addPositiveFullTwists m w).length = 12 * m + w.length := by
  induction m with
  | zero => simp [addPositiveFullTwists]
  | succ m ih =>
    rw [addPositiveFullTwists, List.length_append, ih, show fullTwist.length = 12 from rfl]
    omega

theorem positiveRotationTorusWord_length (m : Nat) :
    (positiveRotationTorusWord m).length = 12 * m + 3 :=
  length_addPositiveFullTwists m rotation

private theorem append3 (t ti : Rat) (u v : BraidWord 3) (col : Column3 Rat) :
    burauWord t ti (u ++ v) col = burauWord t ti u (burauWord t ti v col) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, burauWord, ih]

private theorem append2 (t ti : Rat) (u v : BraidWord 3) (col : Column2 Rat) :
    foldedBurauWord t ti (u ++ v) col = foldedBurauWord t ti u (foldedBurauWord t ti v col) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, foldedBurauWord, ih]

private theorem action3 (t ti : Rat) (u : Column3 Rat) :
    burauWord t ti rotation u =
      fun j => if j = 0 then -t * u 2 else if j = 1 then t * (u 0 - u 2) else t * (u 1 - u 2) := by
  funext j
  rcases fin_three j with rfl | rfl | rfl <;> simp [rotation, burauWord, burauGenerator] <;> grind

private theorem action2 (t ti : Rat) (u : Column2 Rat) :
    foldedBurauWord t ti rotation u =
      fun
        | .parallel => -t * u .nested
        | .nested => -(t * t) * u .parallel := by
  funext j
  cases j <;> simp [rotation, foldedBurauWord, foldCrossing, burauGenerator2] <;> grind

private theorem fullTwist3 (t ti : Rat) (u : Column3 Rat) :
    burauWord t ti fullTwist u = fun j => t ^ (4 : Nat) * u j := by
  simp only [fullTwist, append3, action3]
  funext j
  rcases fin_three j with rfl | rfl | rfl <;> simp <;> grind

private theorem fullTwist2 (t ti : Rat) (u : Column2 Rat) :
    foldedBurauWord t ti fullTwist u = fun j => t ^ (6 : Nat) * u j := by
  simp only [fullTwist, append2, action2]
  funext j
  cases j <;> simp <;> grind

private theorem twistedAction3 (t ti : Rat) (m : Nat) (w : BraidWord 3) (u : Column3 Rat) :
    burauWord t ti (addPositiveFullTwists m w) u = fun j => t ^ (4*m) * burauWord t ti w u j := by
  induction m with
  | zero => simp [addPositiveFullTwists, Rat.pow_zero, Rat.one_mul]
  | succ m ih =>
    rw [addPositiveFullTwists, append3, fullTwist3, ih,
      show 4*(m+1) = 4*m+4 by omega, Lean.Grind.Semiring.pow_add]
    funext j
    grind

private theorem twistedAction2 (t ti : Rat) (m : Nat) (w : BraidWord 3) (u : Column2 Rat) :
    foldedBurauWord t ti (addPositiveFullTwists m w) u =
      fun j => t ^ (6*m) * foldedBurauWord t ti w u j := by
  induction m with
  | zero => simp [addPositiveFullTwists, Rat.pow_zero, Rat.one_mul]
  | succ m ih =>
    rw [addPositiveFullTwists, append2, fullTwist2, ih,
      show 6*(m+1) = 6*m+6 by omega, Lean.Grind.Semiring.pow_add]
    funext j
    grind

theorem standardBurauTrace_addPositiveFullTwists (t ti : Rat) (m : Nat) (w : BraidWord 3) :
    standardBurauTrace t ti (addPositiveFullTwists m w) = t ^ (4*m) * standardBurauTrace t ti w := by
  simp only [standardBurauTrace, twistedAction3]
  grind

theorem foldedBurauTrace_addPositiveFullTwists (t ti : Rat) (m : Nat) (w : BraidWord 3) :
    foldedBurauTrace t ti (addPositiveFullTwists m w) = t ^ (6*m) * foldedBurauTrace t ti w := by
  simp only [foldedBurauTrace, twistedAction2]
  grind

private theorem torusTrace3 (m : Nat) :
    standardBurauTrace 4 (1/4) (positiveRotationTorusWord m) = -4 * (256 : Rat)^m := by
  have diagonal0 : burauWord 4 (1/4) rotation (supported 0 (1 : Rat)) 0 = 0 := by decide +kernel
  have diagonal1 : burauWord 4 (1/4) rotation (supported 1 (1 : Rat)) 1 = 0 := by decide +kernel
  have diagonal2 : burauWord 4 (1/4) rotation (supported 2 (1 : Rat)) 2 = -4 := by decide +kernel
  have power : (4 : Rat) ^ (4 * m) = (256 : Rat) ^ m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 4*(m+1) = 4*m+4 by omega, Lean.Grind.Semiring.pow_add, ih,
        Rat.pow_succ 256 m, show (4 : Rat) ^ (4 : Nat) = 256 by decide +kernel]
  rw [positiveRotationTorusWord, standardBurauTrace_addPositiveFullTwists, power]
  simp only [standardBurauTrace, diagonal0, diagonal1, diagonal2]
  grind

private theorem torusTrace2 (m : Nat) :
    foldedBurauTrace (4 : Rat) (1/4) (positiveRotationTorusWord m) = 0 := by
  have p : foldedBurauWord 4 (1/4) rotation (supported .parallel (1 : Rat)) .parallel = 0 := by
    decide +kernel
  have q : foldedBurauWord 4 (1/4) rotation (supported .nested (1 : Rat)) .nested = 0 := by
    decide +kernel
  rw [positiveRotationTorusWord, foldedBurauTrace_addPositiveFullTwists]
  simp only [foldedBurauTrace, p, q, Rat.mul_zero, Rat.add_zero]

private theorem fullTwistPermutation (x : Nat) :
    ClosurePermutation.follow (fullTwist.map Crossing.index) x = x := by
  by_cases hx : x < 4
  · have casesX : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases casesX with rfl | rfl | rfl | rfl <;> decide +kernel
  · have hx0 : x ≠ 0 := by omega
    have hx1 : x ≠ 1 := by omega
    have hx2 : x ≠ 2 := by omega
    have hx3 : x ≠ 3 := by omega
    change ClosurePermutation.follow ([0,1,2,0,1,2,0,1,2,0,1,2] : List (Fin 3)) x = x
    simp [ClosurePermutation.follow, ClosurePermutation.swap, hx0, hx1, hx2, hx3]

private theorem fullTwistsPermutation (m : Nat) (w : BraidWord 3) (x : Nat) :
    ClosurePermutation.follow ((addPositiveFullTwists m w).map Crossing.index) x =
      ClosurePermutation.follow (w.map Crossing.index) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [addPositiveFullTwists, List.map_append]
    have append (u v : List (Fin 3)) :
        ClosurePermutation.follow (u ++ v) x =
          ClosurePermutation.follow v (ClosurePermutation.follow u x) := List.foldl_append
    rw [append, fullTwistPermutation, ih]

theorem addPositiveFullTwists_isKnot_iff (m : Nat) (w : BraidWord 3) :
    IsKnot ⟨3, addPositiveFullTwists m w⟩ ↔ IsKnot ⟨3,w⟩ := by
  unfold IsKnot
  rw [ClosurePermutation.componentCount_eq_cycleCount, ClosurePermutation.componentCount_eq_cycleCount,
    ClosurePermutation.cycleCount_eq_of_follow_eq (fullTwistsPermutation m w)]

theorem positiveRotationTorusWord_isKnot (m : Nat) : IsKnot ⟨3, positiveRotationTorusWord m⟩ := by
  rw [positiveRotationTorusWord, addPositiveFullTwists_isKnot_iff]
  unfold IsKnot
  rw [ClosurePermutation.componentCount_eq_cycleCount]
  decide +kernel

/-- All positive full twists of the four-strand rotation have nonunit Jones
polynomial. The t = 4 constraint would force a negative number to be positive. -/
theorem positiveRotationTorusWord_not_unit (m : Nat) (pos : 0 < m) :
    jonesCoefficient ⟨3, positiveRotationTorusWord m⟩ ≠ oneCoefficient := by
  intro unit
  have trace := unitJones_traceAtFour _ (positiveRotationTorusWord_isKnot m) unit
  rw [torusTrace3, torusTrace2] at trace
  have h : (4 : Rat) ^ (-((writhe (positiveRotationTorusWord m)+1)/2)) > 0 :=
    Rat.zpow_pos (by decide)
  have lower : (256 : Rat)^m ≥ 256 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have geOne (k : Nat) : (256 : Rat)^k ≥ 1 := by
      induction k with
      | zero => decide +kernel
      | succ k ih => rw [Rat.pow_succ]; grind
    rw [Rat.pow_succ]
    have powerLower := geOne n
    grind
  grind

theorem writhe_addPositiveFullTwists (m : Nat) (w : BraidWord 3) :
    writhe (addPositiveFullTwists m w) = writhe w + 12*(m : Int) := by
  induction m with
  | zero => simp [addPositiveFullTwists]
  | succ m ih =>
    have append (a b : BraidWord 3) : writhe (a ++ b) = writhe a + writhe b := by
      simp [writhe]
    rw [addPositiveFullTwists, append, ih, show writhe fullTwist = 12 by decide +kernel]
    omega

private theorem minusOne_evenNatPower (n : Nat) : (-1 : Rat) ^ (2*n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Lean.Grind.Semiring.pow_add, ih]
    decide +kernel

private theorem unitSign_addPositiveFullTwists (m : Nat) (w : BraidWord 3) :
    (-1 : Rat)^(-((writhe (addPositiveFullTwists m w)+1)/2)) =
      (-1 : Rat)^(-((writhe w+1)/2)) := by
  rw [writhe_addPositiveFullTwists,
    show -((writhe w + 12*(m : Int)+1)/2) = -((writhe w+1)/2) + -((6*m : Nat) : Int) by
      rw [Int.natCast_mul]
      omega,
    Rat.zpow_add (by decide : (-1 : Rat) ≠ 0), Rat.zpow_neg (-1) ((6*m : Nat) : Int),
    Rat.zpow_natCast, show 6*m = 2*(3*m) by omega, minusOne_evenNatPower,
    show (1 : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one]

private theorem evaluate_standardTracePolynomial_addPositiveFullTwists (m : Nat) (w : BraidWord 3)
    (t : Rat) (ht : t ≠ 0) :
    evaluate t (standardTracePolynomial (addPositiveFullTwists m w)) =
      t ^ (2*(2*m)) * evaluate t (standardTracePolynomial w) := by
  rw [evaluate_standardTracePolynomial _ ht, evaluate_standardTracePolynomial _ ht,
    standardBurauTrace_addPositiveFullTwists, show 2*(2*m) = 4*m by omega]

private theorem evaluate_foldedTracePolynomial_addPositiveFullTwists (m : Nat) (w : BraidWord 3)
    (t : Rat) (ht : t ≠ 0) :
    evaluate t (foldedTracePolynomial (addPositiveFullTwists m w)) =
      t ^ (2*(3*m)) * evaluate t (foldedTracePolynomial w) := by
  rw [evaluate_foldedTracePolynomial _ ht, evaluate_foldedTracePolynomial _ ht,
    foldedBurauTrace_addPositiveFullTwists, show 2*(3*m) = 6*m by omega]

private theorem derivativeDifference_addPositiveFullTwists (m : Nat) (w : BraidWord 3) :
    (burauTraceDerivativesAtMinusOne (addPositiveFullTwists m w)).2 -
      (burauTraceDerivativesAtMinusOne (addPositiveFullTwists m w)).1 =
    (burauTraceDerivativesAtMinusOne w).2 - (burauTraceDerivativesAtMinusOne w).1 +
      (4 - 2*foldedBurauTrace (-1 : Rat) (-1) w)*(m : Rat) := by
  have d3 := derivativeAtMinusOne_evenShift _ _ (2*m)
    (evaluate_standardTracePolynomial_addPositiveFullTwists m w)
  have d2 := derivativeAtMinusOne_evenShift _ _ (3*m)
    (evaluate_foldedTracePolynomial_addPositiveFullTwists m w)
  have ht : (-1 : Rat) ≠ 0 := by decide
  have hi : (-1 : Rat)⁻¹ = -1 := by decide +kernel
  rw [evaluate_standardTracePolynomial _ ht, hi, standardBurauTrace_minusOne] at d3
  rw [evaluate_foldedTracePolynomial _ ht, hi] at d2
  simp only [burauTraceDerivativesAtMinusOne, d2, d3, Rat.natCast_mul]
  grind

/-- If the folded trace at minus one differs from two, at most one positive
full-twist index can have a knot closure with unit Jones polynomial. -/
theorem eq_of_unitJones_addPositiveFullTwists (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (trace : foldedBurauTrace (-1 : Rat) (-1) w ≠ 2) {m n : Nat}
    (unitM : jonesCoefficient ⟨3, addPositiveFullTwists m w⟩ = oneCoefficient)
    (unitN : jonesCoefficient ⟨3, addPositiveFullTwists n w⟩ = oneCoefficient) : m = n := by
  have hM := unitJones_traceDerivativesAtMinusOne _
    ((addPositiveFullTwists_isKnot_iff m w).2 knot) unitM
  have hN := unitJones_traceDerivativesAtMinusOne _
    ((addPositiveFullTwists_isKnot_iff n w).2 knot) unitN
  rw [derivativeDifference_addPositiveFullTwists, unitSign_addPositiveFullTwists] at hM hN
  have product : (4-2*foldedBurauTrace (-1 : Rat) (-1) w)*((m : Rat)-(n : Rat)) = 0 := by
    grind
  have factor : 4-2*foldedBurauTrace (-1 : Rat) (-1) w ≠ 0 := by grind
  have equal := (Lean.Grind.Field.of_mul_eq_zero product).resolve_left factor
  exact Rat.natCast_inj.mp (by grind)

private def secondOrderTrace (w : BraidWord 3) : Rat :=
  6 - 2*standardBurauTrace (-1 : Rat) (-1) w +
    secondDerivativeAtMinusOne (foldedTracePolynomial w) -
      secondDerivativeAtMinusOne (standardTracePolynomial w)

private theorem secondOrderTrace_addPositiveFullTwists (m : Nat) (w : BraidWord 3)
    (trace : foldedBurauTrace (-1 : Rat) (-1) w = 2) :
    secondOrderTrace (addPositiveFullTwists m w) = secondOrderTrace w + 24*(m : Rat)^2 +
      (8*(burauTraceDerivativesAtMinusOne w).1 - 12*(burauTraceDerivativesAtMinusOne w).2)*(m : Rat) := by
  have d3 := secondDerivativeAtMinusOne_evenShift _ _ (2*m)
    (evaluate_standardTracePolynomial_addPositiveFullTwists m w)
  have d2 := secondDerivativeAtMinusOne_evenShift _ _ (3*m)
    (evaluate_foldedTracePolynomial_addPositiveFullTwists m w)
  have ht : (-1 : Rat) ≠ 0 := by decide
  have hi : (-1 : Rat)⁻¹ = -1 := by decide +kernel
  rw [evaluate_standardTracePolynomial _ ht, hi, standardBurauTrace_minusOne, trace] at d3
  rw [evaluate_foldedTracePolynomial _ ht, hi, trace] at d2
  simp only [secondOrderTrace, standardBurauTrace_addPositiveFullTwists,
    show 4*m = 2*(2*m) by omega, minusOne_evenNatPower, Rat.one_mul, d2, d3,
    burauTraceDerivativesAtMinusOne, Rat.natCast_mul]
  grind

private theorem fullTwistQuadratic_of_unitJones (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (trace : foldedBurauTrace (-1 : Rat) (-1) w = 2)
    (i : Nat) (unit : jonesCoefficient ⟨3, addPositiveFullTwists i w⟩ = oneCoefficient) :
    let k := (writhe w+1)/2
    let s := (-1 : Rat)^(-k)
    24*(i : Rat)^2 + (4*(writhe w : Rat)-20*s)*(i : Rat) +
      (secondOrderTrace w-2*(k : Rat)*s) = 0 := by
  let k := (writhe w+1)/2
  let s := (-1 : Rat)^(-k)
  have knotI := (addPositiveFullTwists_isKnot_iff i w).2 knot
  have hFirst := unitJones_traceDerivativesAtMinusOne _ knotI unit
  rw [derivativeDifference_addPositiveFullTwists, trace, unitSign_addPositiveFullTwists] at hFirst
  have hFold := foldedTraceDerivativeAtMinusOne_eq w
  rw [trace] at hFold
  have linear :
      8*(burauTraceDerivativesAtMinusOne w).1 - 12*(burauTraceDerivativesAtMinusOne w).2 =
        4*(writhe w : Rat)-8*s := by
    change _ = s at hFirst
    grind
  have hSecond := unitJones_traceSecondDerivativesAtMinusOne _ knotI unit
  change secondOrderTrace (addPositiveFullTwists i w) = _ at hSecond
  rw [secondOrderTrace_addPositiveFullTwists i w trace, unitSign_addPositiveFullTwists, linear,
    writhe_addPositiveFullTwists,
    show (writhe w + 12*(i : Int)+1)/2 = k + 6*(i : Int) by dsimp [k]; omega] at hSecond
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast] at hSecond
  change _ = 2*((k : Rat)+(6 : Rat)*(i : Rat))*s at hSecond
  change 24*(i : Rat)^2 + (4*(writhe w : Rat)-20*s)*(i : Rat) +
    (secondOrderTrace w - 2*(k : Rat)*s) = 0
  grind

/-- Two distinct unit-Jones indices in one positive full-twist family have
total writhe either ten or minus ten. -/
theorem writheSum_of_distinct_unitJones_addPositiveFullTwists
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) {m n : Nat} (distinct : m ≠ n)
    (unitM : jonesCoefficient ⟨3, addPositiveFullTwists m w⟩ = oneCoefficient)
    (unitN : jonesCoefficient ⟨3, addPositiveFullTwists n w⟩ = oneCoefficient) :
    writhe (addPositiveFullTwists m w)+writhe (addPositiveFullTwists n w) = 10 ∨
      writhe (addPositiveFullTwists m w)+writhe (addPositiveFullTwists n w) = -10 := by
  have trace : foldedBurauTrace (-1 : Rat) (-1) w = 2 := by
    by_cases h : foldedBurauTrace (-1 : Rat) (-1) w = 2
    · exact h
    · exact False.elim (distinct (eq_of_unitJones_addPositiveFullTwists w knot h unitM unitN))
  let k := (writhe w+1)/2
  let s := (-1 : Rat)^(-k)
  have hm := fullTwistQuadratic_of_unitJones w knot trace m unitM
  have hn := fullTwistQuadratic_of_unitJones w knot trace n unitN
  change 24*(m : Rat)^2 + (4*(writhe w : Rat)-20*s)*(m : Rat) +
    (secondOrderTrace w-2*(k : Rat)*s) = 0 at hm
  change 24*(n : Rat)^2 + (4*(writhe w : Rat)-20*s)*(n : Rat) +
    (secondOrderTrace w-2*(k : Rat)*s) = 0 at hn
  have product : ((m : Rat)-(n : Rat))*(24*((m : Rat)+(n : Rat))+4*(writhe w : Rat)-20*s) = 0 := by
    grind
  have ne : (m : Rat) ≠ (n : Rat) := fun equality => distinct (Rat.natCast_inj.mp equality)
  have linear := (Lean.Grind.Field.of_mul_eq_zero product).resolve_left (by grind)
  have sum : ((writhe (addPositiveFullTwists m w)+writhe (addPositiveFullTwists n w) : Int) : Rat) =
      10*s := by
    rw [writhe_addPositiveFullTwists, writhe_addPositiveFullTwists]
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
    grind
  have sq : s*s = 1 := by
    dsimp [s]
    rw [← Rat.zpow_add (by decide : (-1 : Rat) ≠ 0),
      show -k + -k = 2*(-k) by omega, minusOne_evenExponent]
  have factors : (s-1)*(s+1) = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero factors with pos | neg
  · left
    apply Rat.intCast_inj.mp
    change _ = (10 : Rat)
    grind
  · right
    apply Rat.intCast_inj.mp
    change _ = (-10 : Rat)
    grind

/-- A positive full-twist family has at most one unit-Jones index on each
side of zero writhe. -/
theorem eq_of_unitJones_addPositiveFullTwists_of_same_writhe_side
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) {m n : Nat}
    (unitM : jonesCoefficient ⟨3, addPositiveFullTwists m w⟩ = oneCoefficient)
    (unitN : jonesCoefficient ⟨3, addPositiveFullTwists n w⟩ = oneCoefficient)
    (same : (0 ≤ writhe (addPositiveFullTwists m w) ∧ 0 ≤ writhe (addPositiveFullTwists n w)) ∨
      (writhe (addPositiveFullTwists m w) ≤ 0 ∧ writhe (addPositiveFullTwists n w) ≤ 0)) :
    m = n := by
  by_cases h : m = n
  · exact h
  have sum := writheSum_of_distinct_unitJones_addPositiveFullTwists w knot h unitM unitN
  rw [writhe_addPositiveFullTwists, writhe_addPositiveFullTwists] at sum same
  rcases same with pos | neg <;> rcases sum with upper | lower <;> omega

/-- A positive full twist of a unit-Jones knot word of nonnegative writhe
cannot have unit Jones polynomial. -/
theorem not_unitJones_of_positiveFullTwist_of_nonnegative_writhe
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (baseUnit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (writheNonnegative : 0 ≤ writhe w) (m : Nat) (positive : 0 < m) :
    jonesCoefficient ⟨3, addPositiveFullTwists m w⟩ ≠ oneCoefficient := by
  intro unit
  have twistedWrithe : 0 ≤ writhe (addPositiveFullTwists m w) := by
    rw [writhe_addPositiveFullTwists]
    omega
  have same := eq_of_unitJones_addPositiveFullTwists_of_same_writhe_side w knot
    (m := 0) (n := m) baseUnit unit (Or.inl ⟨writheNonnegative, twistedWrithe⟩)
  omega

/-- In any positive full-twist family of four-strand knot words, three
distinct indices cannot all have unit Jones polynomial. -/
theorem not_three_unitJones_addPositiveFullTwists (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    {m n p : Nat} (mn : m < n) (np : n < p)
    (unitM : jonesCoefficient ⟨3, addPositiveFullTwists m w⟩ = oneCoefficient)
    (unitN : jonesCoefficient ⟨3, addPositiveFullTwists n w⟩ = oneCoefficient)
    (unitP : jonesCoefficient ⟨3, addPositiveFullTwists p w⟩ = oneCoefficient) : False := by
  by_cases mid : 0 ≤ writhe (addPositiveFullTwists n w)
  · have right : 0 ≤ writhe (addPositiveFullTwists p w) := by
      rw [writhe_addPositiveFullTwists] at mid ⊢
      omega
    exact (Nat.ne_of_lt np) (eq_of_unitJones_addPositiveFullTwists_of_same_writhe_side w knot
      unitN unitP (Or.inl ⟨mid, right⟩))
  · have left : writhe (addPositiveFullTwists m w) ≤ 0 := by
      rw [writhe_addPositiveFullTwists] at mid ⊢
      omega
    exact (Nat.ne_of_lt mn) (eq_of_unitJones_addPositiveFullTwists_of_same_writhe_side w knot
      unitM unitN (Or.inr ⟨left, by omega⟩))

end Jones.TL₄
