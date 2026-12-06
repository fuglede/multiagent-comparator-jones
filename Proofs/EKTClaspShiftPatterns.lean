import Proofs.EKTClaspTwistReconnection
import Proofs.SparseLaurentShiftPatterns

/-! The exact unit-Jones test for three twist blocks uses nine translated
Laurent polynomials. The shift comparisons are bounded by their support. -/

namespace Jones.EKT

open BoundaryMatchingTransfer SparseLaurent Lean.Grind

/-- Fixed data for inserting three variable twist blocks into a clasp. -/
structure TripleTwistClasp where
  front : BraidWord 3
  between : BraidWord 3
  following : BraidWord 3
  tail : BraidWord 3
  firstGap : Fin 3
  secondGap : Fin 3
  thirdGap : Fin 3
  leftBox : BracketVector
  rightBox : BracketVector

def TripleTwistClasp.word (clasp : TripleTwistClasp) (left middle right : List Sign) : BraidWord 3 :=
  clasp.front ++ (twistBlock clasp.firstGap left ++ (clasp.between ++
    (twistBlock clasp.secondGap middle ++ (clasp.following ++
      (twistBlock clasp.thirdGap right ++ clasp.tail)))))

def TripleTwistClasp.normalized (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : Int) : Polynomial :=
  addShift [] (claspBracketFor (clasp.word left middle right) clasp.leftBox clasp.rightBox)
    (-3*writhe) (Khovanov.paritySign writhe)

/-- A projector channel, or the loop factor times the target monomial. -/
abbrev ClaspSpectralTerm := Option (Bool × Bool × Bool)

def claspProjectorTerms : List (Bool × Bool × Bool) :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
    (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

def claspSpectralTerms : List ClaspSpectralTerm := none :: claspProjectorTerms.map some

def TripleTwistClasp.numerator (clasp : TripleTwistClasp) : ClaspSpectralTerm → Polynomial
  | none => loopPolynomial 3
  | some (p,q,r) => claspTripleLaurent clasp.front clasp.firstGap clasp.between clasp.secondGap
      clasp.following clasp.thirdGap clasp.tail clasp.leftBox clasp.rightBox p q r

private def channelShift (writhe : Int) (turnback : Bool) : Int :=
  if turnback then -3*writhe else writhe

private def channelSign (writhe : Int) (turnback : Bool) : Int :=
  if turnback then Khovanov.paritySign writhe else 1

/-- The monomial shifts of the eight spectral terms and the target. -/
def claspSpectralShift (left middle right writhe : Int) : ClaspSpectralTerm → Int
  | none => 3*writhe
  | some (p,q,r) => channelShift left p + channelShift middle q + channelShift right r

/-- Subtract the target term and use the eigenvalue sign for each turnback channel. -/
def claspSpectralWeight (left middle right writhe : Int) : ClaspSpectralTerm → Int
  | none => -Khovanov.paritySign writhe
  | some (p,q,r) => channelSign left p * channelSign middle q * channelSign right r

private theorem loop_nonzero {a : Rat} (ha : a ≠ 0) : TwoPassTrace.loopValue a ≠ 0 := by
  have square_nonneg (x : Rat) : 0 ≤ x*x := by
    by_cases nonneg : 0 ≤ x
    · exact Rat.mul_nonneg nonneg nonneg
    · have h : 0 ≤ -x := by grind
      simpa only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using Rat.mul_nonneg h h
  have square_pos : 0 < a*a := by
    have nonneg := square_nonneg a
    have nonzero : a*a ≠ 0 := by simp [Rat.mul_eq_zero,ha]
    grind
  have square : a^(2 : Int) = a*a := by
    rw [show (2 : Int) = 1+1 by decide, Rat.zpow_add ha, Rat.zpow_one]
  have inverseSquare : a^(-2 : Int) = (a^(-1 : Int))*(a^(-1 : Int)) := by
    rw [show (-2 : Int) = -1 + -1 by decide, Rat.zpow_add ha]
  rw [TwoPassTrace.loopValue, square, inverseSquare]
  have h := square_nonneg (a^(-1 : Int))
  grind

private theorem singleTurnback (a : Rat) (ha : a ≠ 0) (s : Sign) :
    a^s.exponent + TwoPassTrace.loopValue a * a^(-s.exponent) = -(a^(-3*s.exponent)) := by
  have positive (e : Int) : a^(2 : Int)*a^e = a^(2+e) := (Rat.zpow_add ha 2 e).symm
  have negative (e : Int) : a^(-2 : Int)*a^e = a^(-2+e) := (Rat.zpow_add ha (-2) e).symm
  cases s
  · have h₁ := positive (-1)
    have h₂ := negative (-1)
    simp only [Sign.exponent, TwoPassTrace.loopValue, Int.mul_one]
    grind
  · have h₁ := positive 1
    have h₂ := negative 1
    simp only [Sign.exponent, TwoPassTrace.loopValue, Int.neg_neg, Int.mul_neg, Int.mul_one]
    grind

theorem claspTwistWeights (a : Rat) (ha : a ≠ 0) (signs : List Sign) :
    throughTwistWeight a signs = a^twistWrithe signs ∧
    turnbackTwistWeight a signs = (-1 : Rat)^signs.length * a^(-3*twistWrithe signs) := by
  induction signs with
  | nil => simp [twistWrithe, throughTwistWeight, turnbackTwistWeight]
  | cons s tail ih =>
    constructor
    · change a^s.exponent * throughTwistWeight a tail = a^(s.exponent+twistWrithe tail)
      rw [ih.1, Rat.zpow_add ha]
    · change (a^s.exponent + TwoPassTrace.loopValue a*a^(-s.exponent))*turnbackTwistWeight a tail =
        (-1 : Rat)^(tail.length+1) * a^(-3*(s.exponent+twistWrithe tail))
      rw [singleTurnback a ha, ih.2, Rat.pow_succ,
        show (-3 : Int)*(s.exponent+twistWrithe tail) = -3*s.exponent + -3*twistWrithe tail by omega,
        Rat.zpow_add ha]
      grind

private theorem cast_twist_parity (signs : List Sign) :
    (Khovanov.paritySign (twistWrithe signs) : Rat) = (-1 : Rat)^signs.length := by
  rw [Khovanov.paritySign, twistWrithe_parity, negOne_pow]
  by_cases even : signs.length % 2 = 0
  · have parity : ((signs.length % 2 : Nat) : Int) = 0 := by omega
    rw [ite_eq_left parity, ite_eq_left even]
    decide +kernel
  · have parity : ((signs.length % 2 : Nat) : Int) ≠ 0 := by omega
    rw [ite_eq_right parity, ite_eq_right even]
    decide +kernel

private theorem evaluate_spectralSum (clasp : TripleTwistClasp) (left middle right : List Sign)
    (writhe : Int) (a : Rat) (ha : a ≠ 0) :
    (claspSpectralTerms.map fun term =>
      (claspSpectralWeight (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe term : Rat) *
        a^(claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe term) * evaluate a (clasp.numerator term)).sum =
      TwoPassTrace.loopValue a^3 *
        (claspEvaluation a (clasp.word left middle right) clasp.leftBox clasp.rightBox -
          (Khovanov.paritySign writhe : Rat)*a^(3*writhe)) := by
  have hd : TwoPassTrace.loopValue a ≠ 0 := loop_nonzero ha
  have terminal : evaluate a (loopPolynomial 3) = TwoPassTrace.loopValue a^3 := by
    rw [loopPolynomial, evaluate_timesLoopPower a ha]
    simp [evaluate, Rat.zpow_zero, Rat.add_zero, Rat.mul_one]
  rw [TripleTwistClasp.word, claspEvaluation_threeTwists a hd]
  simp only [claspSpectralTerms, claspProjectorTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    claspSpectralShift, claspSpectralWeight, TripleTwistClasp.numerator, terminal,
    evaluate_claspTripleLaurent a ha hd, channelShift, channelSign, ite_eq_left,
    Bool.false_eq_true, ite_false, Rat.intCast_mul, cast_twist_parity, Rat.intCast_neg,
    Rat.intCast_one, Rat.zpow_add ha, twistChannelSum, (claspTwistWeights a ha left).1,
    (claspTwistWeights a ha left).2, (claspTwistWeights a ha middle).1,
    (claspTwistWeights a ha middle).2, (claspTwistWeights a ha right).1,
    (claspTwistWeights a ha right).2]
  grind

private theorem evaluate_normalized (clasp : TripleTwistClasp) (left middle right : List Sign)
    (writhe : Int) (a : Rat) (ha : a ≠ 0) :
    evaluate a (clasp.normalized left middle right writhe) =
      (Khovanov.paritySign writhe : Rat) * a^(-3*writhe) *
        claspEvaluation a (clasp.word left middle right) clasp.leftBox clasp.rightBox := by
  rw [TripleTwistClasp.normalized, evaluate_addShift _ ha, ← claspEvaluation_correct _ ha]
  simp only [show evaluate a [] = 0 from rfl, Rat.zero_add, Rat.mul_assoc]

/-- At a nonzero parameter the normalized bracket is one exactly
when the evaluated spectral sum, including its target term, vanishes. -/
theorem TripleTwistClasp.evaluate_eq_one_iff_spectralSum (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : Int) (a : Rat) (ha : a ≠ 0) :
    evaluate a (clasp.normalized left middle right writhe) = 1 ↔
      (claspSpectralTerms.map fun term =>
        (claspSpectralWeight (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe term : Rat) *
          a^(claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe term) * evaluate a (clasp.numerator term)).sum = 0 := by
  rw [evaluate_normalized _ _ _ _ _ _ ha, evaluate_spectralSum _ _ _ _ _ _ ha]
  have hd : TwoPassTrace.loopValue a^3 ≠ 0 := by
    simp [Rat.pow_succ, Rat.mul_eq_zero, loop_nonzero ha]
  have powers : a^(-3*writhe)*a^(3*writhe) = 1 := by
    rw [← Rat.zpow_add ha, show (-3 : Int)*writhe+3*writhe=0 by omega, Rat.zpow_zero]
  have signs : (Khovanov.paritySign writhe : Rat)*(Khovanov.paritySign writhe : Rat) = 1 := by
    unfold Khovanov.paritySign
    split <;> decide +kernel
  have cancel : ((Khovanov.paritySign writhe : Rat)*a^(-3*writhe)) *
      ((Khovanov.paritySign writhe : Rat)*a^(3*writhe)) = 1 := by grind
  grind [Rat.mul_eq_zero]

/-- An exact unit Jones test for arbitrary twists and writhe. The fixed
spectral numerators determine the support interval used by the checker. -/
theorem TripleTwistClasp.unit_iff_check (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe lo hi : Int)
    (support : ∀ i ∈ claspSpectralTerms, SupportedIn (clasp.numerator i) lo hi) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      checkShiftedSum claspSpectralTerms clasp.numerator (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe)
        (claspSpectralWeight (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe) lo hi = true := by
  rw [checkShiftedSum_iff _ _ _ _ support, shiftedCoefficient_zero_iff]
  let pointwise := clasp.evaluate_eq_one_iff_spectralSum left middle right writhe
  have one (a : Rat) : evaluate a [(0,1)] = 1 := by simp [evaluate, Rat.zpow_zero, Rat.add_zero]
  have coefficients : coefficient [(0,1)] = oneCoefficient := by
    funext e
    simp [coefficient, oneCoefficient]
  constructor
  · intro unit a ha
    apply (pointwise a ha).mp
    rw [evaluate_congr a (congrFun (unit.trans coefficients.symm)), one]
  · intro zero
    rw [← coefficients]
    exact coefficient_eq_of_evaluations _ _ fun a ha => (pointwise a ha).mpr (zero a ha) |>.trans (one a).symm

private def spectralIndex : ClaspSpectralTerm → Nat
  | none => 0
  | some (p,q,r) => 1 + 4*p.toNat + 2*q.toNat + r.toNat

private def numeratorTable (clasp : TripleTwistClasp) : Array Polynomial :=
  (claspSpectralTerms.map clasp.numerator).toArray

private def tableNumerator (table : Array Polynomial) (term : ClaspSpectralTerm) : Polynomial :=
  table[spectralIndex term]!

private theorem tableNumerator_eq (clasp : TripleTwistClasp) :
    tableNumerator (numeratorTable clasp) = clasp.numerator := by
  funext term
  cases term with
  | none => rfl
  | some term =>
    obtain ⟨p,q,r⟩ := term
    cases p <;> cases q <;> cases r <;> rfl

/-- Compute the exact unit Jones test using the support of the nine fixed terms. -/
def TripleTwistClasp.checkUnit (clasp : TripleTwistClasp) : Int → Int → Int → Int → Bool :=
  let table := numeratorTable clasp
  let polys := tableNumerator table
  let bounds := shiftedSupportBounds claspSpectralTerms polys
  fun left middle right writhe =>
    checkShiftedSum claspSpectralTerms polys (claspSpectralShift left middle right writhe)
      (claspSpectralWeight left middle right writhe) bounds.1 bounds.2

theorem TripleTwistClasp.unit_iff_checkUnit (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : Int) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      clasp.checkUnit (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe = true := by
  simp only [TripleTwistClasp.checkUnit, tableNumerator_eq]
  exact clasp.unit_iff_check left middle right writhe _ _
    (shiftedSupportBounds_sound claspSpectralTerms clasp.numerator)

/-- For a fixed clasp, the exact unit Jones test is constant when the
weights and the bounded relative gaps of the spectral terms agree. -/
theorem TripleTwistClasp.unit_iff_of_boundedGaps (clasp : TripleTwistClasp)
    (left middle right left' middle' right' : List Sign) (writhe writhe' lo hi : Int)
    (support : ∀ i ∈ claspSpectralTerms, SupportedIn (clasp.numerator i) lo hi)
    (weights : claspSpectralWeight (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe =
      claspSpectralWeight (twistWrithe left') (twistWrithe middle') (twistWrithe right') writhe')
    (gaps : ∀ i ∈ claspSpectralTerms, ∀ j ∈ claspSpectralTerms,
      boundedGap (hi-lo) (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe i)
        (claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe j) =
      boundedGap (hi-lo) (claspSpectralShift (twistWrithe left') (twistWrithe middle') (twistWrithe right') writhe' i)
        (claspSpectralShift (twistWrithe left') (twistWrithe middle') (twistWrithe right') writhe' j)) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      coefficient (clasp.normalized left' middle' right' writhe') = oneCoefficient := by
  rw [clasp.unit_iff_check left middle right writhe lo hi support,
    clasp.unit_iff_check left' middle' right' writhe' lo hi support, weights,
    checkShiftedSum_eq_of_boundedGaps _ _ _ _ _ _ _ gaps]

/-- A unit polynomial requires an overlapping spectral term at the top
degree of the translated loop polynomial. -/
theorem TripleTwistClasp.unit_has_target_overlap (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe lo hi : Int)
    (support : ∀ i ∈ claspSpectralTerms, SupportedIn (clasp.numerator i) lo hi)
    (unit : coefficient (clasp.normalized left middle right writhe) = oneCoefficient) :
    ∃ term ∈ claspProjectorTerms,
      lo ≤ 3*writhe+6 - claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe (some term) ∧
      3*writhe+6 - claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe (some term) ≤ hi := by
  let shift := claspSpectralShift (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe
  let weight := claspSpectralWeight (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe
  have checked := (clasp.unit_iff_check left middle right writhe lo hi support).mp unit
  have zero := (checkShiftedSum_iff _ _ _ _ support).mp checked (3*writhe+6)
  apply Classical.byContradiction
  intro apart
  have contribution (term : Bool × Bool × Bool) (mem : term ∈ claspProjectorTerms) :
      weight (some term) * coefficient (clasp.numerator (some term))
        (3*writhe+6 - shift (some term)) = 0 := by
    have absent : ¬ (lo ≤ 3*writhe+6 - shift (some term) ∧
        3*writhe+6 - shift (some term) ≤ hi) := fun bounds => apart ⟨term, mem, bounds⟩
    have outside : 3*writhe+6 - shift (some term) < lo ∨ hi < 3*writhe+6 - shift (some term) := by
      omega
    have included : some term ∈ claspSpectralTerms :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem mem)
    rw [support _ included _ outside, Int.mul_zero]
  change shiftedCoefficient claspSpectralTerms clasp.numerator shift weight (3*writhe+6) = 0 at zero
  simp only [shiftedCoefficient, claspSpectralTerms, List.map_cons, List.sum_cons, List.map_map] at zero
  change weight none * coefficient (clasp.numerator none) (3*writhe+6-shift none) +
    (claspProjectorTerms.map fun term => weight (some term) *
      coefficient (clasp.numerator (some term)) (3*writhe+6-shift (some term))).sum = 0 at zero
  rw [List.map_congr_left (g := fun _ => (0 : Int)) contribution,
    List.map_const', List.sum_replicate_int, Int.mul_zero, Int.add_zero] at zero
  have top : coefficient (loopPolynomial 3) 6 = -1 := by decide +kernel
  change -Khovanov.paritySign writhe * coefficient (loopPolynomial 3) (3*writhe+6-3*writhe) = 0 at zero
  rw [show (3 : Int)*writhe+6-3*writhe = 6 by omega, top] at zero
  unfold Khovanov.paritySign at zero
  split at zero <;> omega

private def lastExponentInterval (lo hi first second writhe : Int) : Int × Int :=
  (3*writhe+6-hi-max first (-3*first)-max second (-3*second),
   3*writhe+6-lo-min first (-3*first)-min second (-3*second))

/-- Fixing the first two blocks and writhe leaves a finite interval
for one of the two monomial exponents of the last block. -/
theorem TripleTwistClasp.unit_last_exponent_bounds (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe lo hi : Int)
    (support : ∀ i ∈ claspSpectralTerms, SupportedIn (clasp.numerator i) lo hi)
    (unit : coefficient (clasp.normalized left middle right writhe) = oneCoefficient) :
    let a := twistWrithe left
    let b := twistWrithe middle
    let c := twistWrithe right
    let bds := lastExponentInterval lo hi a b writhe
    (bds.1 ≤ c ∧ c ≤ bds.2) ∨ (bds.1 ≤ -3*c ∧ -3*c ≤ bds.2) := by
  obtain ⟨⟨p,q,r⟩, _, lower, upper⟩ :=
    clasp.unit_has_target_overlap left middle right writhe lo hi support unit
  have extrema (signs : List Sign) (channel : Bool) :
      min (twistWrithe signs) (-3*twistWrithe signs) ≤ channelShift (twistWrithe signs) channel ∧
      channelShift (twistWrithe signs) channel ≤ max (twistWrithe signs) (-3*twistWrithe signs) := by
    cases channel
    · exact ⟨Int.min_le_left _ _, Int.le_max_left _ _⟩
    · exact ⟨Int.min_le_right _ _, Int.le_max_right _ _⟩
  obtain ⟨firstLower, firstUpper⟩ := extrema left p
  obtain ⟨secondLower, secondUpper⟩ := extrema middle q
  simp only [claspSpectralShift] at lower upper
  dsimp only [lastExponentInterval]
  cases r
  · rw [show channelShift (twistWrithe right) false = twistWrithe right from rfl] at lower upper
    exact .inl ⟨by omega, by omega⟩
  · rw [show channelShift (twistWrithe right) true = -3*twistWrithe right from rfl] at lower upper
    exact .inr ⟨by omega, by omega⟩

private def lastSearchBound (lo hi first second writhe : Int) : Nat :=
  let interval := lastExponentInterval lo hi first second writhe
  (max (-interval.1) interval.2).toNat

/-- List exactly the net twists of the last block that give unit Jones
for the supplied first two net twists and writhe. -/
def TripleTwistClasp.lastExponents (clasp : TripleTwistClasp) (first second writhe : Int) : List Int :=
  let table := numeratorTable clasp
  let polys := tableNumerator table
  let bounds := shiftedSupportBounds claspSpectralTerms polys
  let bound := lastSearchBound bounds.1 bounds.2 first second writhe
  let values := (List.range (2*bound+1)).map fun (i : Nat) => (i : Int) - (bound : Int)
  values.filter fun n => checkShiftedSum claspSpectralTerms polys (claspSpectralShift first second n writhe)
    (claspSpectralWeight first second n writhe) bounds.1 bounds.2

theorem TripleTwistClasp.unit_iff_mem_lastExponents (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : Int) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      twistWrithe right ∈ clasp.lastExponents (twistWrithe left) (twistWrithe middle) writhe := by
  let support := shiftedSupportBounds claspSpectralTerms clasp.numerator
  let interval := lastExponentInterval support.1 support.2 (twistWrithe left) (twistWrithe middle) writhe
  let bound := lastSearchBound support.1 support.2 (twistWrithe left) (twistWrithe middle) writhe
  let values := (List.range (2*bound+1)).map fun (i : Nat) => (i : Int) - (bound : Int)
  simp only [TripleTwistClasp.lastExponents, tableNumerator_eq, List.mem_filter]
  change _ ↔ twistWrithe right ∈ values ∧
    clasp.checkUnit (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe = true
  constructor
  · intro unit
    refine ⟨?_, (clasp.unit_iff_checkUnit left middle right writhe).mp unit⟩
    have bound_eq : (bound : Int) = ((max (-interval.1) interval.2).toNat : Int) := rfl
    have lower : -(bound : Int) ≤ interval.1 := by
      have h := Int.le_max_left (-interval.1) interval.2
      omega
    have upper : interval.2 ≤ (bound : Int) := by
      have h := Int.le_max_right (-interval.1) interval.2
      omega
    have fits := clasp.unit_last_exponent_bounds left middle right writhe support.1 support.2
      (shiftedSupportBounds_sound claspSpectralTerms clasp.numerator) unit
    change (interval.1 ≤ twistWrithe right ∧ twistWrithe right ≤ interval.2) ∨
      (interval.1 ≤ -3*twistWrithe right ∧ -3*twistWrithe right ≤ interval.2) at fits
    have lo : -(bound : Int) ≤ twistWrithe right := by rcases fits with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    have hi : twistWrithe right ≤ (bound : Int) := by rcases fits with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    apply List.mem_map.mpr
    exact ⟨(twistWrithe right+(bound : Int)).toNat, List.mem_range.mpr (by omega), by omega⟩
  · rintro ⟨_, checked⟩
    exact (clasp.unit_iff_checkUnit left middle right writhe).mpr checked

end Jones.EKT
