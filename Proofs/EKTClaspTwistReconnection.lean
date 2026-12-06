import Proofs.EKTClaspReconnection
import Proofs.EKTClaspTwistTransfer

/-!
# Arbitrary twist insertions in the EKT Hopf clasp

The bracket pairing reduces the entire block to two scalar factors.
The normalized values at parameters one and two exclude unit Jones
for every twist block at an orientation-compatible clasp site.
-/

namespace Jones.EKT

open BoundaryMatchingTransfer SparseLaurent Lean.Grind

private abbrev Directions := Fin 4 → Bool

/-- Insert a block of crossings at one gap of the clasp. -/
def claspTwistInsertion (cut : ClaspCut) (gap : Fin 3) (signs : List Sign) : BraidWord 3 :=
  claspWord.take cut.val ++ (twistBlock gap signs ++ claspWord.drop cut.val)

private def claspChangedWrithe (word : BraidWord 3) : Int :=
  ll₂Writhe + (orientation word).1 - (orientation claspWord).1

private def twistWrithe (signs : List Sign) : Int := (signs.map Sign.exponent).sum

private def addWrithe (state : Int × Directions) (amount : Int) : Int × Directions :=
  (state.1+amount,state.2)

private theorem orientFold_addWrithe (word : BraidWord 3) (state : Int × Directions) (amount : Int) :
    word.foldl orientStep (addWrithe state amount) = addWrithe (word.foldl orientStep state) amount := by
  induction word generalizing state with
  | nil => rfl
  | cons c word ih =>
    simp only [List.foldl_cons]
    have step : orientStep (addWrithe state amount) c = addWrithe (orientStep state c) amount := by
      apply Prod.ext
      · simp only [orientStep, addWrithe]
        ac_rfl
      · rfl
    rw [step, ih]

private theorem orientBlock (gap : Fin 3) (signs : List Sign) (w : Int) (d : Directions)
    (parallel : d gap.castSucc = d gap.succ) :
    (twistBlock gap signs).foldl orientStep (w,d) = (w+twistWrithe signs,d) := by
  induction signs generalizing w with
  | nil => simp [twistBlock, twistWrithe]
  | cons s tail ih =>
    have step : orientStep (w,d) (⟨gap,s⟩ : Crossing 3) = (w+s.exponent,d) := by
      apply Prod.ext
      · simp [orientStep, parallel]
      · funext j
        simp only [orientStep]
        split
        · rename_i h
          subst j
          exact parallel.symm
        · split
          · rename_i h
            subst j
            exact parallel
          · rfl
    simp only [twistBlock, List.map_cons, List.foldl_cons, step, twistWrithe, List.sum_cons]
    change (twistBlock gap tail).foldl orientStep (w+s.exponent,d) = _
    rw [ih]
    simp only [twistWrithe, Int.add_assoc]

private theorem parallel_orientation_twist (cut : ClaspCut) (gap : Fin 3) (signs : List Sign)
    (parallel : parallelAt cut gap = true) :
    orientation (claspTwistInsertion cut gap signs) = addWrithe (orientation claspWord) (twistWrithe signs) := by
  have combined : (claspWord.drop cut.val).foldl orientStep (orientation (claspWord.take cut.val)) =
      orientation claspWord := by
    unfold orientation
    rw [← List.foldl_append, List.take_append_drop]
  have same := beq_iff_eq.mp parallel
  have block := orientBlock gap signs (orientation (claspWord.take cut.val)).1
    (orientation (claspWord.take cut.val)).2 same
  calc
    _ = (claspWord.drop cut.val).foldl orientStep
        ((twistBlock gap signs).foldl orientStep (orientation (claspWord.take cut.val))) := by
      simp only [orientation, claspTwistInsertion, List.foldl_append]
    _ = _ := by
      rw [show (twistBlock gap signs).foldl orientStep (orientation (claspWord.take cut.val)) =
        addWrithe (orientation (claspWord.take cut.val)) (twistWrithe signs) from block,
        orientFold_addWrithe, combined]

private theorem parallel_twist_writhe (cut : ClaspCut) (gap : Fin 3) (signs : List Sign)
    (parallel : parallelAt cut gap = true) :
    claspChangedWrithe (claspTwistInsertion cut gap signs) = twistWrithe signs := by
  rw [claspChangedWrithe, parallel_orientation_twist cut gap signs parallel, ll₂_writhe]
  simp only [addWrithe]
  omega

private theorem twistWrithe_parity (signs : List Sign) :
    twistWrithe signs % 2 = ((signs.length % 2 : Nat) : Int) := by
  induction signs with
  | nil => rfl
  | cons s tail ih =>
    change (s.exponent + twistWrithe tail) % 2 = (((tail.length + 1) % 2 : Nat) : Int)
    cases s <;> simp only [Sign.exponent] <;> omega

/-- Normalized clasp polynomial after inserting any number of crossings at one gap. -/
def twistReconnectionPolynomial (cut : ClaspCut) (gap : Fin 3) (signs : List Sign) : Polynomial :=
  let word := claspTwistInsertion cut gap signs
  let writhe := claspChangedWrithe word
  let bracket := claspBracketFor word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
  addShift [] bracket (-3*writhe) (Khovanov.paritySign writhe)

private def claspValue (a : Rat) (word : BraidWord 3) : Rat :=
  claspEvaluation a word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)

private def capValue (a : Rat) (cut : ClaspCut) (gap : Fin 3) : Rat :=
  claspCapEvaluation a (claspWord.take cut.val) gap (claspWord.drop cut.val) tangleFiveOneTwo
    (mirrorBracket tangleFiveOneTwo)

private theorem claspValue_original (a : Rat) (ha : a ≠ 0) :
    claspValue a claspWord = TwoPassTrace.loopValue a := by
  rw [claspValue, claspEvaluation_correct _ ha, ← claspBracket, fiveOneTwo_clasp_bracket,
    loopPolynomial, evaluate_timesLoopPower a ha]
  simp [evaluate, Rat.zpow_zero, Rat.add_zero]

private theorem claspValue_twist (a : Rat) (ha : a ≠ 0) (cut : ClaspCut) (gap : Fin 3) (signs : List Sign) :
    let d := TwoPassTrace.loopValue a
    d * claspValue a (claspTwistInsertion cut gap signs) =
      throughTwistWeight a signs * (d*d-capValue a cut gap) + turnbackTwistWeight a signs * capValue a cut gap := by
  have h := claspEvaluation_twist a (claspWord.take cut.val) gap signs (claspWord.drop cut.val)
    tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
  rw [List.take_append_drop] at h
  change _ = throughTwistWeight a signs * (TwoPassTrace.loopValue a * claspValue a claspWord - capValue a cut gap) +
    turnbackTwistWeight a signs * capValue a cut gap at h
  rwa [claspValue_original a ha] at h

private theorem twistPolynomial_evaluate (a : Rat) (ha : a ≠ 0) (cut : ClaspCut) (gap : Fin 3)
    (signs : List Sign) (parallel : parallelAt cut gap = true) :
    evaluate a (twistReconnectionPolynomial cut gap signs) =
      (Khovanov.paritySign (twistWrithe signs) : Rat) * a^(-3*twistWrithe signs) *
        claspValue a (claspTwistInsertion cut gap signs) := by
  rw [twistReconnectionPolynomial, parallel_twist_writhe cut gap signs parallel,
    evaluate_addShift _ ha, ← claspEvaluation_correct _ ha]
  simp only [show evaluate a [] = 0 from rfl, Rat.zero_add, Rat.mul_assoc, claspValue]

private theorem one_zpow (n : Int) : (1 : Rat)^n = 1 := by
  have onePow (k : Nat) : (1 : Rat)^k = 1 := by
    induction k <;> simp_all [Rat.pow_succ]
  cases n with
  | ofNat k => exact onePow k
  | negSucc k =>
    change ((1 : Rat)^(k+1))⁻¹ = 1
    rw [onePow]
    decide +kernel

private theorem negOne_pow (n : Nat) : (-1 : Rat)^n = if n%2 = 0 then 1 else -1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ, ih]
    split <;> split <;> first | omega | decide +kernel

private theorem twistWeights_one (signs : List Sign) :
    throughTwistWeight 1 signs = 1 ∧ turnbackTwistWeight 1 signs = (-1 : Rat)^signs.length := by
  induction signs with
  | nil => decide +kernel
  | cons s tail ih =>
    have weight : (1 : Rat)^s.exponent + TwoPassTrace.loopValue 1 * (1 : Rat)^(-s.exponent) = -1 := by
      cases s <;> decide +kernel
    constructor
    · change (1 : Rat)^s.exponent * throughTwistWeight 1 tail = 1
      simp [one_zpow, ih.1]
    · change ((1 : Rat)^s.exponent + TwoPassTrace.loopValue 1 * (1 : Rat)^(-s.exponent)) *
        turnbackTwistWeight 1 tail = (-1 : Rat)^(tail.length+1)
      rw [weight, ih.2, Rat.pow_succ, Rat.mul_comm]

private theorem throughWeight_pos (signs : List Sign) : 0 < throughTwistWeight 2 signs := by
  induction signs with
  | nil => decide +kernel
  | cons s tail ih =>
    exact Rat.mul_pos (Rat.zpow_pos (by decide : (0 : Rat) < 2)) ih

private theorem turnbackWeight_sign (signs : List Sign) :
    (signs.length % 2 = 0 → 0 < turnbackTwistWeight 2 signs) ∧
    (signs.length % 2 = 1 → turnbackTwistWeight 2 signs < 0) := by
  induction signs with
  | nil => decide +kernel
  | cons s tail ih =>
    let c := (2 : Rat)^s.exponent + TwoPassTrace.loopValue 2 * (2 : Rat)^(-s.exponent)
    have negative : c < 0 := by
      cases s <;> decide +kernel
    constructor
    · intro even
      change 0 < c * turnbackTwistWeight 2 tail
      have tailNegative := ih.2 (by simp only [List.length_cons] at even; omega)
      have cPos : 0 < -c := Rat.lt_neg_iff.mpr (by simpa using negative)
      have tailPos : 0 < -turnbackTwistWeight 2 tail := Rat.lt_neg_iff.mpr (by simpa using tailNegative)
      simpa only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using Rat.mul_pos cPos tailPos
    · intro odd
      change c * turnbackTwistWeight 2 tail < 0
      have tailPos := ih.1 (by simp only [List.length_cons] at odd; omega)
      exact (Rat.mul_neg_iff_of_pos_right tailPos).mpr negative

private theorem loopValue_two : TwoPassTrace.loopValue 2 = (-17/4 : Rat) := by decide +kernel

private theorem loopValue_one : TwoPassTrace.loopValue 1 = (-2 : Rat) := by decide +kernel

private theorem capValue_gt_loopSquare (cut : ClaspCut) (gap : Fin 3) (parallel : parallelAt cut gap = true) :
    TwoPassTrace.loopValue 2 * TwoPassTrace.loopValue 2 < capValue 2 cut gap := by
  have writhe : reconnectionWrithe cut gap .positive = 1 := by
    change claspChangedWrithe (claspTwistInsertion cut gap [.positive]) = 1
    rw [parallel_twist_writhe cut gap [.positive] parallel]
    rfl
  let raw := claspValue 2 (claspTwistInsertion cut gap [.positive])
  have exactSingle := parallel_reconnection_value_at_two cut gap .positive parallel
  rw [reconnectionAtTwo, writhe] at exactSingle
  change (-1/8 : Rat)*raw = -247027877809567287599 / 1099511627776 at exactSingle
  have lower : (1 : Rat) < raw := by
    have size : (-247027877809567287599 / 1099511627776 : Rat) < -1/8 := by decide +kernel
    grind
  have pair := claspValue_twist 2 (by decide) cut gap [.positive]
  have straight : throughTwistWeight 2 [.positive] = 2 := by decide +kernel
  have turnback : turnbackTwistWeight 2 [.positive] = (-1/8 : Rat) := by decide +kernel
  dsimp only at pair
  rw [loopValue_two, straight, turnback] at pair
  change (-17/4 : Rat)*raw = _ at pair
  rw [loopValue_two]
  grind

theorem parallel_twist_even_at_one (cut : ClaspCut) (gap : Fin 3) (signs : List Sign)
    (parallel : parallelAt cut gap = true) (even : signs.length % 2 = 0) :
    evaluate 1 (twistReconnectionPolynomial cut gap signs) = -2 := by
  obtain ⟨straight,turnback⟩ := twistWeights_one signs
  rw [negOne_pow, even, ite_eq_left rfl] at turnback
  have pair := claspValue_twist 1 (by decide) cut gap signs
  dsimp only at pair
  rw [loopValue_one, straight, turnback] at pair
  have raw : claspValue 1 (claspTwistInsertion cut gap signs) = -2 := by grind
  rw [twistPolynomial_evaluate 1 (by decide) cut gap signs parallel, Khovanov.paritySign,
    twistWrithe_parity, even, one_zpow, raw]
  decide +kernel

theorem parallel_twist_odd_at_two (cut : ClaspCut) (gap : Fin 3) (signs : List Sign)
    (parallel : parallelAt cut gap = true) (odd : signs.length % 2 = 1) :
    evaluate 2 (twistReconnectionPolynomial cut gap signs) < 0 := by
  let d := TwoPassTrace.loopValue 2
  let c := capValue 2 cut gap
  have loop : d = (-17/4 : Rat) := loopValue_two
  have capLower : d*d < c := capValue_gt_loopSquare cut gap parallel
  have capPos : 0 < c := by
    rw [loop] at capLower
    grind
  have throughNeg : throughTwistWeight 2 signs * (d*d-c) < 0 :=
    (Rat.mul_neg_iff_of_pos_left (throughWeight_pos signs)).mpr (by grind)
  have turnbackNeg : turnbackTwistWeight 2 signs * c < 0 :=
    (Rat.mul_neg_iff_of_pos_right capPos).mpr ((turnbackWeight_sign signs).2 odd)
  have pair := claspValue_twist 2 (by decide) cut gap signs
  change d * claspValue 2 (claspTwistInsertion cut gap signs) = _ at pair
  have rawNeg : d * claspValue 2 (claspTwistInsertion cut gap signs) < 0 := by
    rw [pair]
    change throughTwistWeight 2 signs * (d*d-c) + turnbackTwistWeight 2 signs * c < 0
    grind
  have rawPos : 0 < claspValue 2 (claspTwistInsertion cut gap signs) := by
    rw [loop] at rawNeg
    grind
  rw [twistPolynomial_evaluate 2 (by decide) cut gap signs parallel, Khovanov.paritySign,
    twistWrithe_parity, odd]
  change (-1 : Rat) * (2 : Rat)^(-3*twistWrithe signs) * claspValue 2 (claspTwistInsertion cut gap signs) < 0
  have normalization : 0 < (2 : Rat)^(-3*twistWrithe signs) := Rat.zpow_pos (by decide)
  exact (Rat.mul_neg_iff_of_pos_right rawPos).mpr ((Rat.mul_neg_iff_of_pos_right normalization).mpr (by decide))

/-- No twist block at an orientation-compatible clasp site produces unit Jones. -/
theorem parallel_twist_reconnection_nonunit (cut : ClaspCut) (gap : Fin 3) (signs : List Sign)
    (parallel : parallelAt cut gap = true) : coefficient (twistReconnectionPolynomial cut gap signs) ≠ oneCoefficient := by
  intro unit
  have unitAt (a : Rat) : evaluate a (twistReconnectionPolynomial cut gap signs) = 1 := by
    have h := evaluate_congr a (fun e => by rw [congrFun unit e]; simp [coefficient, oneCoefficient])
      (q := [(0,1)])
    simpa [evaluate, Rat.zpow_zero, Rat.add_zero] using h
  by_cases even : signs.length % 2 = 0
  · have h := parallel_twist_even_at_one cut gap signs parallel even
    rw [unitAt 1] at h
    exact (by decide : (1 : Rat) ≠ -2) h
  · have h := parallel_twist_odd_at_two cut gap signs parallel (by omega)
    rw [unitAt 2] at h
    exact (by decide : ¬ (1 : Rat) < 0) h

end Jones.EKT
