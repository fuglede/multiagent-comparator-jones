import Proofs.EKTClaspReconnection
import Proofs.EKTClaspTwistTransfer

/-!
# Arbitrary twist insertions in the EKT Hopf clasp

The bracket pairing reduces the entire block to two scalar factors.
Every even block keeps the original unnormalized evaluation at one.
Every odd block gives a bracket at two between consecutive powers of
two. These values exclude unit Jones under any writhe normalization.
-/

namespace Jones.EKT

open BoundaryMatchingTransfer SparseLaurent Lean.Grind

private abbrev Directions := Fin 4 → Bool

/-- Insert a block of crossings at one gap of the clasp. -/
def claspTwistInsertion (cut : ClaspCut) (gap : Fin 3) (signs : List Sign) : BraidWord 3 :=
  claspWord.take cut.val ++ (twistBlock gap signs ++ claspWord.drop cut.val)

private def claspChangedWrithe (word : BraidWord 3) : Int :=
  ll₂Writhe + (orientation word).1 - (orientation claspWord).1

/-- The sum of the crossing signs in a twist block. -/
def twistWrithe (signs : List Sign) : Int := (signs.map Sign.exponent).sum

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

theorem twistWrithe_parity (signs : List Sign) :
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

theorem negOne_pow (n : Nat) : (-1 : Rat)^n = if n%2 = 0 then 1 else -1 := by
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

private theorem loopValue_two : TwoPassTrace.loopValue 2 = (-17/4 : Rat) := by decide +kernel

private theorem loopValue_one : TwoPassTrace.loopValue 1 = (-2 : Rat) := by decide +kernel

private theorem claspValue_even_at_one (cut : ClaspCut) (gap : Fin 3) (signs : List Sign)
    (even : signs.length % 2 = 0) :
    claspValue 1 (claspTwistInsertion cut gap signs) = -2 := by
  obtain ⟨straight,turnback⟩ := twistWeights_one signs
  rw [negOne_pow, even, ite_eq_left rfl] at turnback
  have pair := claspValue_twist 1 (by decide) cut gap signs
  dsimp only at pair
  rw [loopValue_one, straight, turnback] at pair
  grind

theorem parallel_twist_even_at_one (cut : ClaspCut) (gap : Fin 3) (signs : List Sign)
    (parallel : parallelAt cut gap = true) (even : signs.length % 2 = 0) :
    evaluate 1 (twistReconnectionPolynomial cut gap signs) = -2 := by
  rw [twistPolynomial_evaluate 1 (by decide) cut gap signs parallel, Khovanov.paritySign,
    twistWrithe_parity, even, one_zpow, claspValue_even_at_one cut gap signs even]
  decide +kernel

private def capScaleExponent (cut : ClaspCut) (gap : Fin 3) : Nat :=
  if [(0,0),(2,1),(4,2),(8,0)].contains (cut.val,gap.val) then 21
  else if [(0,2),(4,0),(6,1),(8,2)].contains (cut.val,gap.val) then 33
  else 29

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem singleCrossing_window (cut : ClaspCut) (gap : Fin 3) :
    let c := 17+2*claspValue 2 (claspTwistInsertion cut gap [.positive])
    let u := (2 : Rat)^capScaleExponent cut gap
    (17/4 : Rat)*u + (289/16 : Rat) < c ∧ c < 8*u := by
  revert cut gap
  decide +kernel

private theorem capValue_window (cut : ClaspCut) (gap : Fin 3) :
    let c := capValue 2 cut gap
    let u := (2 : Rat)^capScaleExponent cut gap
    (17/4 : Rat)*u < c-(289/16 : Rat) ∧ c < 8*u := by
  have pair := claspValue_twist 2 (by decide) cut gap [.positive]
  have straight : throughTwistWeight 2 [.positive] = 2 := by decide +kernel
  have turnback : turnbackTwistWeight 2 [.positive] = (-1/8 : Rat) := by decide +kernel
  dsimp only at pair
  rw [loopValue_two, straight, turnback] at pair
  have cap : capValue 2 cut gap = 17+2*claspValue 2 (claspTwistInsertion cut gap [.positive]) := by grind
  have window := singleCrossing_window cut gap
  dsimp only at window ⊢
  rw [← cap] at window
  exact ⟨by grind, window.2⟩

theorem twistWeights_two (signs : List Sign) :
    throughTwistWeight 2 signs = (2 : Rat)^twistWrithe signs ∧
    turnbackTwistWeight 2 signs = (-1 : Rat)^signs.length * (2 : Rat)^(-3*twistWrithe signs) := by
  have nonzero : (2 : Rat) ≠ 0 := by decide
  induction signs with
  | nil => decide +kernel
  | cons s tail ih =>
    have weight : (2 : Rat)^s.exponent + TwoPassTrace.loopValue 2 * (2 : Rat)^(-s.exponent) =
        -(2 : Rat)^(-3*s.exponent) := by cases s <;> decide +kernel
    constructor
    · change (2 : Rat)^s.exponent * throughTwistWeight 2 tail = (2 : Rat)^(s.exponent+twistWrithe tail)
      rw [ih.1, Rat.zpow_add nonzero]
    · change ((2 : Rat)^s.exponent + TwoPassTrace.loopValue 2 * (2 : Rat)^(-s.exponent)) *
        turnbackTwistWeight 2 tail = (-1 : Rat)^(tail.length+1) * (2 : Rat)^(-3*(s.exponent+twistWrithe tail))
      rw [weight, ih.2, Rat.pow_succ,
        show (-3 : Int)*(s.exponent+twistWrithe tail) = -3*s.exponent + -3*twistWrithe tail by omega,
        Rat.zpow_add nonzero]
      grind

theorem two_zpow_mono {x y : Int} (h : x ≤ y) : (2 : Rat)^x ≤ (2 : Rat)^y := by
  have one_le (n : Nat) : (1 : Rat) ≤ (2 : Rat)^n := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      rw [Rat.pow_succ]
      have two_le := Rat.mul_le_mul_of_nonneg_right ih (by decide : (0 : Rat) ≤ 2)
      grind
  have diff : y = x + ((y-x).toNat : Int) := by omega
  calc
    (2 : Rat)^x = (2 : Rat)^x * 1 := (Rat.mul_one _).symm
    _ ≤ (2 : Rat)^x * (2 : Rat)^(y-x).toNat :=
      Rat.mul_le_mul_of_nonneg_left (one_le _) (Rat.le_of_lt (Rat.zpow_pos (by decide)))
    _ = (2 : Rat)^y := by
      rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0), ← diff]

private theorem dominant_channel (w : Int) (nonzero : w ≠ 0) :
    let p := (2 : Rat)^w
    let q := (2 : Rat)^(-3*w)
    let t := (2 : Rat)^(max w (-3*w))
    (p = t ∨ q = t) ∧ p+q ≤ (17/16 : Rat)*t := by
  have small : min w (-3*w) ≤ max w (-3*w)-4 := by
    by_cases h : w ≤ -3*w
    · rw [Int.min_eq_left h, Int.max_eq_right h]
      omega
    · have h' : -3*w ≤ w := by omega
      rw [Int.min_eq_right h', Int.max_eq_left h']
      omega
  have minor := two_zpow_mono small
  have negFour : (2 : Rat)^(-4 : Int) = (1/16 : Rat) := by decide +kernel
  rw [show max w (-3*w)-4 = max w (-3*w)+(-4) by omega,
    Rat.zpow_add (by decide : (2 : Rat) ≠ 0), negFour] at minor
  dsimp only
  by_cases h : w ≤ -3*w
  · rw [Int.min_eq_left h, Int.max_eq_right h] at minor
    rw [Int.max_eq_right h]
    exact ⟨.inr rfl, by grind⟩
  · have h' : -3*w ≤ w := by omega
    rw [Int.min_eq_right h', Int.max_eq_left h'] at minor
    rw [Int.max_eq_left h']
    exact ⟨.inl rfl, by grind⟩

private theorem weighted_value_interval (p q t u c r : Rat) (pPos : 0 < p) (qPos : 0 < q)
    (dominance : p = t ∨ q = t) (sumBound : p+q ≤ (17/16 : Rat)*t) (uPos : 0 < u)
    (lowerCap : (17/4 : Rat)*u < c-(289/16 : Rat)) (upperCap : c < 8*u)
    (value : (17/4 : Rat)*r = p*(c-(289/16 : Rat)) + q*c) :
    t*u < r ∧ r < 2*(t*u) := by
  have scalePos : 0 < t := by rcases dominance with h | h <;> rw [← h] <;> assumption
  have capPos : 0 < c := by grind
  have subPos : 0 < c-(289/16 : Rat) := by grind
  have first := Rat.mul_lt_mul_of_pos_left lowerCap pPos
  have second := Rat.mul_lt_mul_of_pos_left (show (17/4 : Rat)*u < c by grind) qPos
  have firstPos := Rat.mul_pos pPos subPos
  have secondPos := Rat.mul_pos qPos capPos
  have lower : (17/4 : Rat)*(t*u) < (17/4 : Rat)*r := by
    rcases dominance with h | h <;> rw [← h] <;> grind
  have scaled := Rat.mul_le_mul_of_nonneg_right sumBound (Rat.le_of_lt capPos)
  have uncapped := Rat.mul_le_mul_of_nonneg_left (show c-(289/16 : Rat) ≤ c by grind) (Rat.le_of_lt pPos)
  have upper := Rat.mul_lt_mul_of_pos_left upperCap (Rat.mul_pos (by decide +kernel : (0 : Rat) < 17/16) scalePos)
  have hUpper : (17/4 : Rat)*r < (17/4 : Rat)*(2*(t*u)) := by grind
  have dPos : (0 : Rat) < 17/4 := by decide +kernel
  exact ⟨(Rat.mul_lt_mul_left dPos).mp lower, (Rat.mul_lt_mul_left dPos).mp hUpper⟩

private theorem claspValue_odd_interval (cut : ClaspCut) (gap : Fin 3) (signs : List Sign)
    (odd : signs.length % 2 = 1) :
    ∃ k : Int, (2 : Rat)^k < claspValue 2 (claspTwistInsertion cut gap signs) ∧
      claspValue 2 (claspTwistInsertion cut gap signs) < (2 : Rat)^(k+1) := by
  let w := twistWrithe signs
  let n := max w (-3*w)
  let b := capScaleExponent cut gap
  let p := (2 : Rat)^w
  let q := (2 : Rat)^(-3*w)
  let u := (2 : Rat)^b
  let t := (2 : Rat)^n
  let r := claspValue 2 (claspTwistInsertion cut gap signs)
  let c := capValue 2 cut gap
  have parity := twistWrithe_parity signs
  rw [odd] at parity
  have nonzero : w ≠ 0 := by change twistWrithe signs ≠ 0; omega
  have ⟨dominant,bound⟩ := dominant_channel w nonzero
  have ⟨lo,hi⟩ := capValue_window cut gap
  have pair := claspValue_twist 2 (by decide) cut gap signs
  obtain ⟨straight,turnback⟩ := twistWeights_two signs
  rw [negOne_pow, odd] at turnback
  dsimp only at pair
  rw [loopValue_two, straight, turnback] at pair
  have value : (17/4 : Rat)*r = p*(c-(289/16 : Rat)) + q*c := by
    change (-17/4 : Rat)*r = p*((-17/4)*(-17/4)-c) + ((-1 : Rat)*q)*c at pair
    grind
  have ⟨lower,upper⟩ := weighted_value_interval p q t u c r (Rat.zpow_pos (by decide))
    (Rat.zpow_pos (by decide)) dominant bound (Rat.pow_pos (by decide)) lo hi value
  refine ⟨n+b, ?_, ?_⟩
  · rwa [Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast]
  · rw [Rat.zpow_add_one (by decide : (2 : Rat) ≠ 0),
      Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_natCast, Rat.mul_comm _ 2]
    exact upper

/-- No arbitrary-length block at any of the 27 clasp sites gives unit
Jones under a writhe normalization, regardless of the choice of writhe. -/
theorem twist_reconnection_nonunit_at_any_writhe (cut : ClaspCut) (gap : Fin 3)
    (signs : List Sign) (writhe : Int) :
    coefficient (addShift [] (claspBracketFor (claspTwistInsertion cut gap signs)
      tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)) (-3*writhe) (Khovanov.paritySign writhe)) ≠
      oneCoefficient := by
  intro unit
  have unitAt (a : Rat) (ha : a ≠ 0) :
      (Khovanov.paritySign writhe : Rat)*a^(-3*writhe)*claspValue a (claspTwistInsertion cut gap signs) = 1 := by
    have one : evaluate a [(0,1)] = 1 := by simp [evaluate, Rat.zpow_zero, Rat.add_zero]
    have h := evaluate_congr a (q := [(0,1)]) (fun e => by rw [congrFun unit e]; simp [coefficient, oneCoefficient])
    rw [evaluate_addShift _ ha, ← claspEvaluation_correct _ ha, one] at h
    simpa only [show evaluate a [] = 0 from rfl, Rat.zero_add, Rat.mul_assoc, claspValue] using h
  by_cases even : signs.length % 2 = 0
  · have h := unitAt 1 (by decide)
    rw [one_zpow, claspValue_even_at_one cut gap signs even] at h
    unfold Khovanov.paritySign at h
    split at h <;> exact (by decide +kernel : _ ≠ _) h
  · obtain ⟨k,lower,upper⟩ := claspValue_odd_interval cut gap signs (by omega)
    have h := unitAt 2 (by decide)
    have powPos : 0 < (2 : Rat)^(-3*writhe) := Rat.zpow_pos (by decide)
    have rPos : 0 < claspValue 2 (claspTwistInsertion cut gap signs) := by
      have basePos : (0 : Rat) < (2 : Rat)^k := Rat.zpow_pos (by decide)
      grind
    unfold Khovanov.paritySign at h
    split at h
    · change (1 : Rat)*(2 : Rat)^(-3*writhe)*claspValue 2 (claspTwistInsertion cut gap signs) = 1 at h
      rw [Rat.one_mul] at h
      have cancel : (2 : Rat)^(-3*writhe) * (2 : Rat)^(3*writhe) = 1 := by
        rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0), show (-3 : Int)*writhe+3*writhe=0 by omega, Rat.zpow_zero]
      have raw : claspValue 2 (claspTwistInsertion cut gap signs) = (2 : Rat)^(3*writhe) := by
        grind [Rat.mul_eq_zero]
      rw [raw] at lower upper
      by_cases le : 3*writhe ≤ k
      · exact (Rat.not_le.mpr lower) (two_zpow_mono le)
      · exact (Rat.not_le.mpr upper) (two_zpow_mono (by omega))
    · change (-1 : Rat)*(2 : Rat)^(-3*writhe)*claspValue 2 (claspTwistInsertion cut gap signs) = 1 at h
      have negative := (Rat.mul_neg_iff_of_pos_right rPos).mpr
        ((Rat.mul_neg_iff_of_pos_right powPos).mpr (by decide : (-1 : Rat) < 0))
      rw [h] at negative
      exact (by decide : ¬ (1 : Rat) < 0) negative

theorem twist_reconnection_nonunit (cut : ClaspCut) (gap : Fin 3) (signs : List Sign) :
    coefficient (twistReconnectionPolynomial cut gap signs) ≠ oneCoefficient :=
  twist_reconnection_nonunit_at_any_writhe cut gap signs (claspChangedWrithe (claspTwistInsertion cut gap signs))

theorem parallel_twist_odd_at_two (cut : ClaspCut) (gap : Fin 3) (signs : List Sign)
    (parallel : parallelAt cut gap = true) (odd : signs.length % 2 = 1) :
    evaluate 2 (twistReconnectionPolynomial cut gap signs) < 0 := by
  obtain ⟨k, lower, _⟩ := claspValue_odd_interval cut gap signs odd
  have rawPos : 0 < claspValue 2 (claspTwistInsertion cut gap signs) := by
    have basePos : (0 : Rat) < (2 : Rat)^k := Rat.zpow_pos (by decide)
    grind
  rw [twistPolynomial_evaluate 2 (by decide) cut gap signs parallel, Khovanov.paritySign,
    twistWrithe_parity, odd]
  change (-1 : Rat) * (2 : Rat)^(-3*twistWrithe signs) * claspValue 2 (claspTwistInsertion cut gap signs) < 0
  have normalization : 0 < (2 : Rat)^(-3*twistWrithe signs) := Rat.zpow_pos (by decide)
  exact (Rat.mul_neg_iff_of_pos_right rawPos).mpr ((Rat.mul_neg_iff_of_pos_right normalization).mpr (by decide))

end Jones.EKT
