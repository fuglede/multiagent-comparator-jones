import Proofs.IntegerPackedCoefficientBand
import Proofs.FourStrandFoldKernelTransfer

/-!
# Unbounded alternating folding-kernel factors

When every run has at least three copies, an asymmetric split between
its two adjacent bridges confines their leading terms to one row.
The product has a nonzero leading trace coefficient above that of
the target trace, independently of the number of runs.
-/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind SparseLaurent LaurentCornerMatrix

/-- A signed power of the first or second folding-kernel generator. -/
structure KernelRun where
  second : Bool
  sign : Sign
  copies : Nat

def KernelRun.word (r : KernelRun) : BraidWord 3 :=
  (List.replicate r.copies (kernelWord r.second r.sign)).flatten

/-- Consecutive runs use different folding-kernel generators. -/
inductive Alternating : KernelRun → List KernelRun → Prop where
  | last {r} : Alternating r []
  | next {r s rest} : r.second ≠ s.second → Alternating s rest → Alternating r (s::rest)

def finalRun (r : KernelRun) : List KernelRun → KernelRun
  | [] => r
  | s::rest => finalRun s rest

/-- When the first run uses the second generator and the last uses the
first generator, their signs must differ for the leading trace argument. -/
def CompatibleEndpoints (first last : KernelRun) : Prop :=
  last.second = false ∧ first.second = true → last.sign ≠ first.sign

def kernelRunsWord : List KernelRun → BraidWord 3
  | [] => []
  | r::rest => r.word ++ kernelRunsWord rest

theorem kernelRunsWord_append (u v : List KernelRun) :
    kernelRunsWord (u++v) = kernelRunsWord u++kernelRunsWord v := by
  induction u with
  | nil => rfl
  | cons r u ih => rw [List.cons_append,kernelRunsWord,ih,kernelRunsWord,List.append_assoc]

def kernelRunsSeed (runs : List KernelRun) : BraidWord 3 :=
  kernelRunsWord runs ++ fifthPowerReferenceSeed .positive

private abbrev preferred := preferredIndex

private theorem preferred_direction (s : Sign) : direction s (preferred s) = 1 := by cases s <;> decide

private theorem other_direction (s : Sign) (i : Fin 3) (hne : i ≠ preferred s) : direction s i ≤ 0 := by
  cases s <;> rcases fin_three i with rfl | rfl | rfl <;> first | exact False.elim (hne rfl) | decide

private def leftCopies (r : KernelRun) : Nat := incomingCopies r.second r.sign

private def rightCopies (r : KernelRun) : Nat := r.copies-leftCopies r

private theorem leftCopies_le_two (r : KernelRun) : leftCopies r ≤ 2 := by
  obtain ⟨side,s,n⟩ := r
  change incomingCopies side s ≤ 2
  cases side <;> cases s <;> decide

private theorem split_copies (r : KernelRun) (enough : 2 ≤ r.copies) :
    leftCopies r+rightCopies r = r.copies := by
  have small := leftCopies_le_two r
  dsimp only [rightCopies]
  omega

private theorem halves_sum (r : KernelRun) (large : 3 ≤ r.copies) :
    leftCopies r+rightCopies r = r.copies := split_copies r (by omega)

private def enter (r : KernelRun) : Matrix Laurent := mul (runBasis r.second) (diagonalPower r.sign (leftCopies r))

private def exit (r : KernelRun) : Matrix Laurent := mul (diagonalPower r.sign (rightCopies r)) (runDualBasis r.second)

private def transfer (r s : KernelRun) : Matrix Laurent := mul (exit r) (enter s)

private def closing (w : BraidWord 3) (r first : KernelRun) : Matrix Laurent :=
  mul (exit r) (mul (wordMatrix w) (enter first))

private def cycleProduct (w : BraidWord 3) (first : KernelRun) (current : KernelRun) : List KernelRun → Matrix Laurent
  | [] => closing w current first
  | next::rest => mul (transfer current next) (cycleProduct w first next rest)

private theorem selected_weight (s : Sign) (n : Nat) : direction s (preferred s)*(n:Int) = n := by
  simp [preferred_direction,Int.one_mul]

private theorem weight_direction_le_one (s : Sign) (i : Fin 3) : direction s i ≤ 1 := by
  by_cases same : i = preferred s
  · rw [same,preferred_direction]
    exact Int.le_refl _
  · exact Int.le_trans (other_direction s i same) (by decide)

private theorem weighted_leading_row (a : Matrix Laurent) (r s : KernelRun) (d : Int)
    (large : 3 ≤ r.copies)
    (bounds : ∀ i j, DegreeLE (a i j) (transferAllowance r.second s.second r.sign s.sign d i j))
    (corner : DegreeLE (a (preferred r.sign) (preferred s.sign)) d)
    (nonzero : laurentCoefficient (a (preferred r.sign) (preferred s.sign)) d ≠ 0) :
    LeadingRow (mul (mul (diagonalPower r.sign (rightCopies r)) a) (diagonalPower s.sign (leftCopies s)))
      ((rightCopies r:Int)+d+(leftCopies s:Int)) (preferred r.sign) (preferred s.sign) := by
  have enough : 3-(leftCopies r:Int) ≤ (rightCopies r:Int) := by
    have := halves_sum r large
    omega
  have comparison (i j : Fin 3) :
      direction r.sign i*(rightCopies r:Int)+transferAllowance r.second s.second r.sign s.sign d i j+
        direction s.sign j*(leftCopies s:Int) ≤
        direction r.sign (preferred r.sign)*(rightCopies r:Int)+d+
          direction s.sign (preferred s.sign)*(leftCopies s:Int)-(if i = preferred r.sign then 0 else 1) := by
    have positive : 0 ≤ 1-direction r.sign i := by have := weight_direction_le_one r.sign i; omega
    have edge := Int.mul_le_mul_of_nonneg_left enough positive
    simp only [Int.sub_mul,Int.one_mul] at edge
    simp only [transferAllowance,show incomingCopies r.second r.sign = leftCopies r from rfl,
      show incomingCopies s.second s.sign = leftCopies s from rfl,Int.sub_mul,Int.one_mul,selected_weight,preferred]
    omega
  have result := leadingRow_of_diagonal_weights a
    (fun i => direction r.sign i*(rightCopies r:Int)) (fun j => direction s.sign j*(leftCopies s:Int))
    (preferred r.sign) (preferred s.sign) (transferAllowance r.second s.second r.sign s.sign d)
    d bounds corner nonzero comparison
  rw [selected_weight,selected_weight] at result
  exact result

private theorem transfer_leading_row (r s : KernelRun) (different : r.second ≠ s.second)
    (large : 3 ≤ r.copies) :
    ∃ d : Int, (rightCopies r:Int)+(leftCopies s:Int) ≤ d ∧
      LeadingRow (transfer r s) d (preferred r.sign) (preferred s.sign) := by
  let sg : Sign := if r.second then .negative else .positive
  obtain ⟨d,nonneg,bounds,corner,nonzero⟩ := ordinary_leading_bounds r.second s.second different r.sign s.sign
  have leading := weighted_leading_row (bridge sg) r s d large bounds corner nonzero
  have form : mul (mul (diagonalPower r.sign (rightCopies r)) (bridge sg))
      (diagonalPower s.sign (leftCopies s)) = transfer r s := by
    rw [show bridge sg = mul (runDualBasis r.second) (runBasis s.second) from (runBridge _ _ different).symm]
    simp [transfer,enter,exit,mul_assoc]
  rw [form] at leading
  exact ⟨_,by omega,leading⟩

private def ClosingLeading (w : BraidWord 3) (r first : KernelRun) : Prop :=
  ∃ d : Int, (rightCopies r:Int)+(leftCopies first:Int)+2 ≤ d ∧
    LeadingRow (closing w r first) d (preferred r.sign) (preferred first.sign)

private theorem closing_leading_row (r first : KernelRun) (compatible : CompatibleEndpoints first r)
    (large : 3 ≤ r.copies) : ClosingLeading (fifthPowerReferenceSeed .positive) r first := by
  obtain ⟨d,lower,bounds,corner,nonzero⟩ := reference_leading_bounds r.second first.second r.sign first.sign compatible
  have leading := weighted_leading_row (referenceBridge r.second first.second) r first d large bounds corner nonzero
  have form : mul (mul (diagonalPower r.sign (rightCopies r)) (referenceBridge r.second first.second))
      (diagonalPower first.sign (leftCopies first)) = closing (fifthPowerReferenceSeed .positive) r first := by
    rw [← runReferenceBridge]
    simp [closing,exit,enter,mul_assoc]
  rw [form] at leading
  exact ⟨_,by omega,leading⟩

private theorem remainder_closing_leading_row (r first : KernelRun) (s : Sign) (n : Nat)
    (short : n = 1 ∨ n = 2) (last : r.second = true) (start : first.second = false)
    (large : 3 ≤ r.copies) : ClosingLeading (firstRemainderWord s n) r first := by
  obtain ⟨d,lower,bounds,corner,nonzero⟩ := remainder_leading_bounds s n short r.sign first.sign
  have actualBounds (i j : Fin 3) : DegreeLE (remainderBridge s n i j)
      (transferAllowance r.second first.second r.sign first.sign d i j) := by
    simpa only [last,start] using bounds i j
  have leading := weighted_leading_row (remainderBridge s n) r first d large actualBounds corner nonzero
  have form : mul (mul (diagonalPower r.sign (rightCopies r)) (remainderBridge s n))
      (diagonalPower first.sign (leftCopies first)) = closing (firstRemainderWord s n) r first := by
    rw [← remainderBridge_eq]
    simp [closing,exit,enter,mul_assoc,last,start]
  rw [form] at leading
  exact ⟨_,by omega,leading⟩

private def copiesSum : List KernelRun → Int
  | [] => 0
  | r::rest => (r.copies:Int)+copiesSum rest

private theorem copiesSum_lower (runs : List KernelRun) (large : ∀ r ∈ runs, 3 ≤ r.copies) :
    (runs.length:Int)*3 ≤ copiesSum runs := by
  induction runs with
  | nil => decide
  | cons r rest ih =>
    have current := large r (by simp)
    have tail := ih (fun s mem => large s (List.mem_cons_of_mem _ mem))
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one,copiesSum]
    omega

private theorem cycleProduct_leading_row (w : BraidWord 3) (first r : KernelRun) (rest : List KernelRun)
    (alt : Alternating r rest) (terminal : ClosingLeading w (finalRun r rest) first)
    (large : ∀ s ∈ r::rest, 3 ≤ s.copies) :
    ∃ d : Int, (rightCopies r:Int)+copiesSum rest+(leftCopies first:Int)+2 ≤ d ∧
      LeadingRow (cycleProduct w first r rest) d (preferred r.sign) (preferred first.sign) := by
  induction alt with
  | @last r =>
    have leading : ClosingLeading w r first := terminal
    simpa [cycleProduct,copiesSum,ClosingLeading] using leading
  | @next r s rest diff _ ih =>
    have largeS := large s (by simp)
    obtain ⟨d,lower,loc⟩ := transfer_leading_row r s diff (large r (by simp))
    obtain ⟨e,below,tail⟩ := ih terminal (fun a mem => large a (List.mem_cons_of_mem _ mem))
    refine ⟨d+e,?_,loc.mul tail⟩
    have halves := halves_sum s largeS
    simp only [copiesSum]
    omega

private def runBlocks : List KernelRun → Matrix Laurent
  | [] => identity
  | r::rest => mul (mul (enter r) (exit r)) (runBlocks rest)

private theorem traceProduct_form (w : BraidWord 3) (first r : KernelRun) (rest : List KernelRun) :
    cycleProduct w first r rest = mul (exit r)
      (mul (runBlocks rest) (mul (wordMatrix w) (enter first))) := by
  induction rest generalizing r with
  | nil => simp [cycleProduct,runBlocks,identity_mul,closing]
  | cons s rest ih => simp [cycleProduct,runBlocks,transfer,ih,mul_assoc]

private theorem traceProduct_trace (w : BraidWord 3) (first : KernelRun) (rest : List KernelRun) :
    trace (cycleProduct w first first rest) = trace (mul (runBlocks (first::rest)) (wordMatrix w)) := by
  rw [traceProduct_form]
  rw [← mul_assoc (runBlocks rest), ← mul_assoc (exit first)]
  rw [trace_mul_comm _ (enter first)]
  simp [runBlocks,mul_assoc]

private theorem runBlock_eval (r : KernelRun) (enough : 2 ≤ r.copies) :
    mul (enter r) (exit r) = scale basisFactor (wordMatrix r.word) := by
  calc
    _ = mul (mul (runBasis r.second) (mul (diagonalPower r.sign (leftCopies r))
        (diagonalPower r.sign (rightCopies r)))) (runDualBasis r.second) := by
      simp [enter,exit,mul_assoc]
    _ = mul (mul (wordMatrix r.word) (runBasis r.second)) (runDualBasis r.second) := by
      rw [diagonalPower_add,split_copies r enough,KernelRun.word,power_basis]
    _ = _ := by rw [mul_assoc,runBasis_cancel,scale_mul_right,mul_identity]

private theorem runBlocks_eq (runs : List KernelRun) (enough : ∀ r ∈ runs, 2 ≤ r.copies) :
    runBlocks runs = scale (basisFactor^runs.length) (wordMatrix (kernelRunsWord runs)) := by
  induction runs with
  | nil =>
    simp [runBlocks,kernelRunsWord,wordMatrix_nil,Semiring.pow_zero]
    funext i j
    exact (Semiring.one_mul _).symm
  | cons r rest ih =>
    rw [runBlocks,runBlock_eval r (enough r (by simp)),ih (fun s mem => enough s (List.mem_cons_of_mem _ mem)),
      scale_mul_left,scale_mul_right,kernelRunsWord,wordMatrix_append,List.length_cons,Semiring.pow_succ]
    funext i j
    simp only [scale]
    grind only

private theorem traceProduct_scaled (w : BraidWord 3) (first : KernelRun) (rest : List KernelRun)
    (enough : ∀ r ∈ first::rest, 2 ≤ r.copies) :
    trace (cycleProduct w first first rest) =
      basisFactor^(first::rest).length*trace (wordMatrix (kernelRunsWord (first::rest)++w)) := by
  rw [traceProduct_trace,runBlocks_eq _ enough,scale_mul_left,trace_scale,wordMatrix_append]

private theorem target_trace (w : BraidWord 3)
    (standard : coefficient (standardTracePolynomial w) = coefficient [(2,-1)]) :
    trace (wordMatrix w) = -(monomial 2) := by
  apply ext_value
  intro u
  have negNonzero : -u.val ≠ 0 := by have := u.property; grind
  have sample := evaluate_congr (-u.val) (congrFun standard)
  rw [evaluate_standardTracePolynomial _ negNonzero,Field.inv_neg] at sample
  rw [wordMatrix_trace,sample,neg_value,monomial_value]
  change (-1:Rat)*(-u.val)^(2:Nat)+0 = -(u.val^(2:Nat))
  simp only [Rat.pow_succ]
  grind only

/-- A word with the prescribed standard trace has the target Laurent trace. -/
theorem wordMatrix_trace_target (w : BraidWord 3)
    (standard : coefficient (standardTracePolynomial w) = coefficient [(2,-1)]) :
    trace (wordMatrix w) = -(monomial 2) := target_trace w standard

private theorem trace_ne_of_closing (w : BraidWord 3) (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (terminal : ClosingLeading w (finalRun first rest) first)
    (large : ∀ s ∈ first::rest, 3 ≤ s.copies) :
    coefficient (standardTracePolynomial (kernelRunsWord (first::rest)++w)) ≠ coefficient [(2,-1)] := by
  intro standard
  obtain ⟨d,lower,corner⟩ := cycleProduct_leading_row w first first rest alt terminal large
  have halves := halves_sum first (large first (by simp))
  have copies := copiesSum_lower (first::rest) large
  simp only [copiesSum,List.length_cons,Int.natCast_add,Int.natCast_one] at copies
  have targetBound : DegreeLE (-monomial 2) 2 := by
    apply DegreeLE.neg
    apply degreeLE_ofPolynomial
    decide
  have limit := ((basisFactor_bound.pow (first::rest).length).mul targetBound)
  have higher : ((first::rest).length:Int)*2+2 < d := by
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
    omega
  have leading := corner.trace.2
  have enough (r : KernelRun) (mem : r ∈ first::rest) : 2 ≤ r.copies := by have := large r mem; omega
  rw [traceProduct_scaled _ _ _ enough,target_trace _ standard] at leading
  exact leading (limit d higher)

private def ordinaryTopDegree (r s : KernelRun) : Int :=
  (rightCopies r:Int)+ordinaryBridgeDegree r.second r.sign s.sign+(leftCopies s:Int)

private def closingTopDegree (r s : KernelRun) : Int :=
  (rightCopies r:Int)+upperClosingDegreeToFirst r.second r.sign s.sign+(leftCopies s:Int)

private def incomingWeight (r : KernelRun) (i : Fin 3) : Int := direction r.sign i*(leftCopies r:Int)
private def outgoingWeight (r : KernelRun) (i : Fin 3) : Int := direction r.sign i*(rightCopies r:Int)

-- Only the distinction between two copies and at least three copies
-- can affect the boundary coefficient.
private def cappedBridgeDegree (r s : KernelRun) (d : Int) (i j : Fin 3) : Int :=
  d+(1-direction r.sign i)*((min r.copies 3-leftCopies r:Nat):Int)+
    (1-direction s.sign j)*(leftCopies s:Int)

private def ordinaryTopMatrix (r s : KernelRun) : Matrix Int := fun i j =>
  bridgeCoefficient (if r.second then .negative else .positive) i j
    (cappedBridgeDegree r s (ordinaryBridgeDegree r.second r.sign s.sign) i j)

private def closingTopMatrix (r s : KernelRun) : Matrix Int := fun i j =>
  referenceBridgeCoefficient r.second false i j (cappedBridgeDegree r s (upperClosingDegreeToFirst r.second r.sign s.sign) i j)

private theorem weight_mono (r s : KernelRun) (enough : 2 ≤ r.copies) (d : Int) (i j : Fin 3) :
    d+(1-direction r.sign i)*(2-(leftCopies r:Int))+(1-direction s.sign j)*(leftCopies s:Int) ≤
      (rightCopies r:Int)+d+(leftCopies s:Int)-outgoingWeight r i-incomingWeight s j := by
  have split := split_copies r enough
  have available : 2-(leftCopies r:Int) ≤ (rightCopies r:Int) := by omega
  have nonneg : 0 ≤ 1-direction r.sign i := by have := weight_direction_le_one r.sign i; omega
  have weight := Int.mul_le_mul_of_nonneg_left available nonneg
  simp only [Int.sub_mul,Int.one_mul,incomingWeight,outgoingWeight] at *
  omega

private theorem cap_bridge_coefficient (p : Laurent) (r s : KernelRun) (enough : 2 ≤ r.copies)
    (d : Int) (i j : Fin 3)
    (bound : DegreeLE p (d+(1-direction r.sign i)*(2-(leftCopies r:Int))+
      (1-direction s.sign j)*(leftCopies s:Int))) :
    laurentCoefficient p ((rightCopies r:Int)+d+(leftCopies s:Int)-outgoingWeight r i-incomingWeight s j) =
      laurentCoefficient p (cappedBridgeDegree r s d i j) := by
  have actual : (rightCopies r:Int)+d+(leftCopies s:Int)-outgoingWeight r i-incomingWeight s j =
      d+(1-direction r.sign i)*(rightCopies r:Int)+(1-direction s.sign j)*(leftCopies s:Int) := by
    simp only [outgoingWeight,incomingWeight]
    grind only
  rw [actual]
  by_cases small : r.copies ≤ 3
  · simp [cappedBridgeDegree,rightCopies,Nat.min_eq_left small]
  by_cases preferred : direction r.sign i = 1
  · simp [cappedBridgeDegree,preferred]
  have loss : 0 < 1-direction r.sign i := by have := weight_direction_le_one r.sign i; omega
  have split := split_copies r enough
  have actualGap : 2-(leftCopies r:Int) < (rightCopies r:Int) := by omega
  have cappedGap : 2-(leftCopies r:Int) < ((min r.copies 3-leftCopies r:Nat):Int) := by
    have incoming := leftCopies_le_two r
    rw [Nat.min_eq_right (by omega : 3 ≤ r.copies)]
    omega
  have a := Int.mul_lt_mul_of_pos_left actualGap loss
  have b := Int.mul_lt_mul_of_pos_left cappedGap loss
  exact (bound _ (by omega)).trans (bound _ (by unfold cappedBridgeDegree; omega)).symm

private theorem ordinary_top (r s : KernelRun) (different : r.second ≠ s.second) (enough : 2 ≤ r.copies)
    (i j : Fin 3) :
    DegreeLE (transfer r s i j) (ordinaryTopDegree r s) ∧
      laurentCoefficient (transfer r s i j) (ordinaryTopDegree r s) = ordinaryTopMatrix r s i j := by
  have next : s.second = !r.second := by cases h : r.second <;> cases k : s.second <;> simp_all
  let sg : Sign := if r.second then .negative else .positive
  have upper := ordinary_twoCopy_upper r.second r.sign s.sign i j
  change DegreeLE (bridge sg i j) _ at upper
  have weights := weight_mono r s enough (ordinaryBridgeDegree r.second r.sign s.sign) i j
  have bounded : DegreeLE (bridge sg i j) (ordinaryTopDegree r s-outgoingWeight r i-incomingWeight s j) := by
    apply upper.mono
    simpa [leftCopies,ordinaryTopDegree,next] using weights
  have result := weighted_coefficient_at_bound (bridge sg) (outgoingWeight r) (incomingWeight s)
    (ordinaryTopDegree r s) i j bounded
  have coefficient := cap_bridge_coefficient (bridge sg i j) r s enough (ordinaryBridgeDegree r.second r.sign s.sign)
    i j (by simpa [leftCopies,next] using upper)
  have bridgeEq : bridge sg = mul (runDualBasis r.second) (runBasis s.second) := (runBridge _ _ different).symm
  rw [bridgeEq] at result coefficient
  rw [ordinaryTopMatrix,bridgeCoefficient_eq,← runBridge _ _ different]
  exact ⟨by simpa [transfer,enter,exit,diagonalPower,incomingWeight,outgoingWeight,mul_assoc] using result.1,
    by simpa [transfer,enter,exit,diagonalPower,incomingWeight,outgoingWeight,mul_assoc,ordinaryTopDegree]
      using result.2.trans coefficient⟩

private theorem closing_top_to_first (r s : KernelRun) (hFirst : s.second = false)
    (enough : 2 ≤ r.copies) (i j : Fin 3) :
    DegreeLE (closing (fifthPowerReferenceSeed .positive) r s i j) (closingTopDegree r s) ∧
      laurentCoefficient (closing (fifthPowerReferenceSeed .positive) r s i j) (closingTopDegree r s) =
        closingTopMatrix r s i j := by
  let d := upperClosingDegreeToFirst r.second r.sign s.sign
  have upper := closing_to_first_twoCopy_upper r.second r.sign s.sign i j
  have weights := weight_mono r s enough d i j
  have bounded : DegreeLE (referenceBridge r.second false i j) (closingTopDegree r s-outgoingWeight r i-incomingWeight s j) := by
    apply upper.mono
    simpa [leftCopies,closingTopDegree,hFirst,d] using weights
  have result := weighted_coefficient_at_bound (referenceBridge r.second false) (outgoingWeight r) (incomingWeight s)
    (closingTopDegree r s) i j bounded
  have coefficient := cap_bridge_coefficient (referenceBridge r.second false i j) r s enough d i j
    (by simpa [leftCopies,hFirst,d] using upper)
  rw [← hFirst,← runReferenceBridge] at result coefficient
  rw [closingTopMatrix,referenceBridgeCoefficient_eq,← hFirst,← runReferenceBridge]
  exact ⟨by simpa [closing,enter,exit,diagonalPower,incomingWeight,outgoingWeight,mul_assoc] using result.1,
    by simpa [closing,enter,exit,diagonalPower,incomingWeight,outgoingWeight,mul_assoc,closingTopDegree,d]
      using result.2.trans coefficient⟩

private def forwardTopDegree (first r : KernelRun) : List KernelRun → Int
  | [] => closingTopDegree r first
  | next::rest => ordinaryTopDegree r next + forwardTopDegree first next rest

private def forwardTopMatrix (first r : KernelRun) : List KernelRun → Matrix Int
  | [] => closingTopMatrix r first
  | next::rest => mul (ordinaryTopMatrix r next) (forwardTopMatrix first next rest)

/-- The selected upper-degree trace coefficient after clearing the
basis factor once per run in the forward endpoint order. -/
def forwardRunTraceTopCoefficient (first : KernelRun) (rest : List KernelRun) : Int :=
  trace (forwardTopMatrix first first rest)

/-- The bound computation only distinguishes zero, one, two, and at
least three copies. -/
def KernelRun.capAtThree (r : KernelRun) : KernelRun := {r with copies := min r.copies 3}

private theorem capBridgeDegree_cap (r s : KernelRun) (d : Int) (i j : Fin 3) :
    cappedBridgeDegree r.capAtThree s.capAtThree d i j = cappedBridgeDegree r s d i j := by
  simp [cappedBridgeDegree,KernelRun.capAtThree,leftCopies,Nat.min_assoc]

private theorem ordinaryTopMatrix_cap (r s : KernelRun) :
    ordinaryTopMatrix r.capAtThree s.capAtThree = ordinaryTopMatrix r s := by
  funext i j
  simp only [ordinaryTopMatrix,KernelRun.capAtThree]
  exact congrArg (bridgeCoefficient (if r.second then .negative else .positive) i j)
    (capBridgeDegree_cap r s (ordinaryBridgeDegree r.second r.sign s.sign) i j)

private theorem closingTopMatrix_cap (r s : KernelRun) :
    closingTopMatrix r.capAtThree s.capAtThree = closingTopMatrix r s := by
  funext i j
  exact congrArg (referenceBridgeCoefficient r.second false i j)
    (capBridgeDegree_cap r s (upperClosingDegreeToFirst r.second r.sign s.sign) i j)

private theorem forwardTopMatrix_cap (first r : KernelRun) (rest : List KernelRun) :
    forwardTopMatrix first.capAtThree r.capAtThree (rest.map KernelRun.capAtThree) = forwardTopMatrix first r rest := by
  induction rest generalizing r with
  | nil => exact closingTopMatrix_cap r first
  | cons s rest ih =>
    simp only [List.map_cons,forwardTopMatrix,ordinaryTopMatrix_cap,ih]

/-- The computed leading coefficient is unchanged when each long run is
replaced by one with three copies. -/
theorem forwardRunTraceTopCoefficient_cap (first : KernelRun) (rest : List KernelRun) :
    forwardRunTraceTopCoefficient first.capAtThree (rest.map KernelRun.capAtThree) =
      forwardRunTraceTopCoefficient first rest :=
  congrArg trace (forwardTopMatrix_cap first first rest)

private theorem forward_cycle_top (first r : KernelRun) (rest : List KernelRun)
    (alt : Alternating r rest) (hFirst : first.second = false)
    (enough : ∀ s ∈ r::rest, 2 ≤ s.copies) :
    let degree := forwardTopDegree first r rest
    let cycle := cycleProduct (fifthPowerReferenceSeed .positive) first r rest
    (rightCopies r:Int)+copiesSum rest+(leftCopies first:Int)+
      upperClosingDegreeToFirst (finalRun r rest).second (finalRun r rest).sign first.sign ≤ degree ∧
      (∀ i j, DegreeLE (cycle i j) degree ∧ laurentCoefficient (cycle i j) degree = forwardTopMatrix first r rest i j) := by
  induction alt with
  | @last r =>
    refine ⟨?_,?_⟩
    · simp [copiesSum,forwardTopDegree,closingTopDegree,finalRun]
      omega
    · exact closing_top_to_first r first hFirst (enough r (by simp))
  | @next r s rest diff _ ih =>
    obtain ⟨below,tail⟩ := ih (fun a mem => enough a (List.mem_cons_of_mem _ mem))
    have edge := ordinary_top r s diff (enough r (by simp))
    have halves := split_copies s (enough s (by simp))
    have nonneg := ordinaryBridgeDegree_nonneg r.second r.sign s.sign
    simp only [forwardTopDegree,cycleProduct,forwardTopMatrix,copiesSum,finalRun]
    refine ⟨?_,fun i j => ⟨matrix_product_degreeLE (fun i j => (edge i j).1) (fun i j => (tail i j).1) i j,?_⟩⟩
    · dsimp [ordinaryTopDegree]
      omega
    · rw [matrix_product_coefficient (fun i j => (edge i j).1) (fun i j => (tail i j).1),mul,
        (edge i 0).2,(edge i 1).2,(edge i 2).2,(tail 0 j).2,(tail 1 j).2,(tail 2 j).2]

/-- A nonzero computed boundary coefficient obstructs the reference
trace for forward alternating runs, including runs of exactly two copies. -/
theorem kernelRunsSeed_trace_ne_of_forwardTopCoefficient (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (hFirst : first.second = false) (hLast : (finalRun first rest).second = true)
    (enough : ∀ s ∈ first::rest, 2 ≤ s.copies) (nonzero : forwardRunTraceTopCoefficient first rest ≠ 0) :
    coefficient (standardTracePolynomial (kernelRunsSeed (first::rest))) ≠ coefficient [(2,-1)] := by
  intro standard
  let degree := forwardTopDegree first first rest
  obtain ⟨below,top⟩ := forward_cycle_top first first rest alt hFirst enough
  have reach : ((first::rest).length:Int)*2+2 < degree := by
    have copies : ∀ tail : List KernelRun, (∀ s ∈ tail, 2 ≤ s.copies) → 2*(tail.length:Int) ≤ copiesSum tail := by
      intro tail
      induction tail with
      | nil => simp [copiesSum]
      | cons s tail ih =>
        intro sizes
        have hs := sizes s (by simp)
        have ht := ih (fun u mem => sizes u (List.mem_cons_of_mem _ mem))
        simp only [List.length_cons,Int.natCast_add,Int.natCast_one,copiesSum]
        omega
    have restCopies := copies rest (fun s mem => enough s (List.mem_cons_of_mem _ mem))
    have headCopies := enough first (by simp)
    have halves := split_copies first headCopies
    simp [hLast,upperClosingDegreeToFirst] at below
    change (rightCopies first:Int)+copiesSum rest+(leftCopies first:Int)+4 ≤ degree at below
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
    omega
  have bound : DegreeLE (-monomial 2) 2 := by
    apply DegreeLE.neg
    apply degreeLE_ofPolynomial
    decide
  have vanish := ((basisFactor_bound.pow (first::rest).length).mul bound) degree reach
  rw [← target_trace _ standard,kernelRunsSeed,← traceProduct_scaled _ _ _ enough] at vanish
  change laurentCoefficient (trace (cycleProduct (fifthPowerReferenceSeed .positive) first first rest))
    (forwardTopDegree first first rest) = 0 at vanish
  simp only [trace,laurentCoefficient_add,(top 0 0).2,(top 1 1).2,(top 2 2).2] at vanish
  exact nonzero vanish

-- At offset `k`, a nonpreferred direction from a run longer than
-- `k+2` lies strictly below the coefficient being read.
private def bandBridgeExponent (r s : KernelRun) (d : Int) (i j : Fin 3) (k : Nat) : Int :=
  d+(1-direction r.sign i)*((min r.copies (k+3)-leftCopies r:Nat):Int)+
    (1-direction s.sign j)*(leftCopies s:Int)-(k:Int)

private theorem cap_weighted_coefficient (p : Laurent) (d loss columnShift : Int)
    (copies incoming k : Nat) (enough : 2 ≤ copies) (small : incoming ≤ 2) (nonneg : 0 ≤ loss)
    (bound : DegreeLE p (d+loss*(2-(incoming:Int))+columnShift)) :
    laurentCoefficient p (d+loss*((copies-incoming:Nat):Int)+columnShift-(k:Int)) =
      laurentCoefficient p (d+loss*((min copies (k+3)-incoming:Nat):Int)+columnShift-(k:Int)) := by
  by_cases short : copies ≤ k+3
  · simp [Nat.min_eq_left short]
  by_cases preferred : loss=0
  · simp [preferred]
  have lossPos : 1 ≤ loss := by omega
  have actualGap : (k:Int)+3-(incoming:Int) ≤ ((copies-incoming:Nat):Int) := by omega
  have cappedGap : (k:Int)+3-(incoming:Int) ≤ ((min copies (k+3)-incoming:Nat):Int) := by
    rw [Nat.min_eq_right (by omega : k+3 ≤ copies)]
    omega
  have strict (n : Int) (adequate : (k:Int)+3-(incoming:Int) ≤ n) :
      loss*(2-(incoming:Int))+(k:Int) < loss*n := by
    have boundCopies : (2-(incoming:Int))+((k:Int)+1) ≤ n := by omega
    have a := Int.mul_le_mul_of_nonneg_left boundCopies nonneg
    have b := Int.mul_le_mul_of_nonneg_right lossPos (by omega : 0 ≤ (k:Int)+1)
    rw [Int.mul_add] at a
    rw [Int.one_mul] at b
    omega
  have actualLead := strict _ actualGap
  have cappedLead := strict _ cappedGap
  exact (bound _ (by omega)).trans (bound _ (by omega)).symm

private theorem cap_bridge_coefficient_at (p : Laurent) (r s : KernelRun) (enough : 2 ≤ r.copies)
    (d : Int) (i j : Fin 3) (k : Nat)
    (bound : DegreeLE p (d+(1-direction r.sign i)*(2-(leftCopies r:Int))+
      (1-direction s.sign j)*(leftCopies s:Int))) :
    laurentCoefficient p ((rightCopies r:Int)+d+(leftCopies s:Int)-(k:Int)-outgoingWeight r i-incomingWeight s j) =
      laurentCoefficient p (bandBridgeExponent r s d i j k) := by
  have actual : (rightCopies r:Int)+d+(leftCopies s:Int)-(k:Int)-outgoingWeight r i-incomingWeight s j =
      d+(1-direction r.sign i)*(rightCopies r:Int)+(1-direction s.sign j)*(leftCopies s:Int)-(k:Int) := by
    simp only [outgoingWeight,incomingWeight]
    grind only
  rw [actual]
  exact cap_weighted_coefficient p d _ _ r.copies (leftCopies r) k enough (leftCopies_le_two r)
    (by have := weight_direction_le_one r.sign i; omega) bound

private theorem weighted_coefficient_at (a : Matrix Laurent) (left right : Fin 3 → Int)
    (degree : Int) (i j : Fin 3) :
    laurentCoefficient (mul (mul (diagonal (fun l => monomial (left l))) a)
      (diagonal (fun m => monomial (right m))) i j) degree = laurentCoefficient (a i j) (degree-left i-right j) := by
  rw [mul_diagonal,diagonal_mul,CommSemiring.mul_comm _ (monomial (right j)),
    laurentCoefficient_monomial_mul,laurentCoefficient_monomial_mul]
  congr 1
  omega

private def ordinaryBand (r s : KernelRun) (i j : Fin 3) (k : Nat) : Int :=
  bridgeCoefficient (if r.second then .negative else .positive) i j
    (bandBridgeExponent r s (ordinaryBridgeDegree r.second r.sign s.sign) i j k)

private def closingBand (r s : KernelRun) (i j : Fin 3) (k : Nat) : Int :=
  referenceBridgeCoefficient r.second false i j (bandBridgeExponent r s (upperClosingDegreeToFirst r.second r.sign s.sign) i j k)

private theorem ordinary_band (r s : KernelRun) (different : r.second ≠ s.second) (enough : 2 ≤ r.copies)
    (k : Nat) (i j : Fin 3) :
    laurentCoefficient (transfer r s i j) (ordinaryTopDegree r s-(k:Int)) = ordinaryBand r s i j k := by
  have next : s.second = !r.second := by cases h : r.second <;> cases k : s.second <;> simp_all
  let sg : Sign := if r.second then .negative else .positive
  have upper := ordinary_twoCopy_upper r.second r.sign s.sign i j
  change DegreeLE (bridge sg i j) _ at upper
  have coefficient := cap_bridge_coefficient_at (bridge sg i j) r s enough (ordinaryBridgeDegree r.second r.sign s.sign)
    i j k (by simpa [leftCopies,next] using upper)
  have weighted := weighted_coefficient_at (bridge sg) (outgoingWeight r) (incomingWeight s)
    (ordinaryTopDegree r s-(k:Int)) i j
  have bridgeEq : bridge sg = mul (runDualBasis r.second) (runBasis s.second) := (runBridge _ _ different).symm
  rw [bridgeEq] at weighted coefficient
  rw [ordinaryBand,bridgeCoefficient_eq,← runBridge _ _ different]
  simpa [transfer,enter,exit,diagonalPower,incomingWeight,outgoingWeight,mul_assoc,ordinaryTopDegree]
    using weighted.trans coefficient

private theorem closing_band_to_first (r s : KernelRun) (hFirst : s.second = false)
    (enough : 2 ≤ r.copies) (k : Nat) (i j : Fin 3) :
    laurentCoefficient (closing (fifthPowerReferenceSeed .positive) r s i j) (closingTopDegree r s-(k:Int)) =
      closingBand r s i j k := by
  let d := upperClosingDegreeToFirst r.second r.sign s.sign
  have upper := closing_to_first_twoCopy_upper r.second r.sign s.sign i j
  have coefficient := cap_bridge_coefficient_at (referenceBridge r.second false i j) r s enough d i j k
    (by simpa [leftCopies,hFirst,d] using upper)
  have weighted := weighted_coefficient_at (referenceBridge r.second false) (outgoingWeight r) (incomingWeight s)
    (closingTopDegree r s-(k:Int)) i j
  rw [← hFirst,← runReferenceBridge] at weighted coefficient
  rw [closingBand,referenceBridgeCoefficient_eq,← hFirst,← runReferenceBridge]
  simpa [closing,enter,exit,diagonalPower,incomingWeight,outgoingWeight,mul_assoc,closingTopDegree,d]
    using weighted.trans coefficient

private def forwardBand (first r : KernelRun) : List KernelRun → Matrix (Nat → Int)
  | [] => closingBand r first
  | next::rest => fun i j k =>
    let nextBand := forwardBand first next rest
    upperConvolution (ordinaryBand r next i 0) (nextBand 0 j) k+
    upperConvolution (ordinaryBand r next i 1) (nextBand 1 j) k+
    upperConvolution (ordinaryBand r next i 2) (nextBand 2 j) k

/-- The selected upper degree for the trace with the basis factor cleared. -/
def forwardRunTraceDegreeBound (first : KernelRun) (rest : List KernelRun) : Int :=
  forwardTopDegree first first rest

/-- The computed trace coefficient at the given offset below the
selected upper degree. -/
def forwardRunTraceBandCoefficient (first : KernelRun) (rest : List KernelRun) (k : Nat) : Int :=
  let entries := forwardBand first first rest
  entries 0 0 k+entries 1 1 k+entries 2 2 k

-- Store a short band between products so later coefficients share
-- the previous matrix calculation.
private abbrev StoredBand (width : Nat) := Vector (Vector (Vector Int width) 3) 3

private def storeBand (width : Nat) (entries : Matrix (Nat → Int)) : StoredBand width :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun k => entries i j k

private def readBand {width : Nat} (stored : StoredBand width) (i j : Fin 3) (k : Nat) : Int :=
  if inside : k < width then stored[i.val][j.val][k] else 0

private theorem read_storeBand (width : Nat) (entries : Matrix (Nat → Int)) (i j : Fin 3) (k : Nat)
    (inside : k < width) : readBand (storeBand width entries) i j k = entries i j k := by
  simp [readBand,storeBand,inside]

private def storedForwardBand (width : Nat) (first r : KernelRun) : List KernelRun → StoredBand width
  | [] => storeBand width (closingBand r first)
  | next::rest =>
    let edge := storeBand width (ordinaryBand r next)
    let tail := storedForwardBand width first next rest
    storeBand width fun i j k =>
      upperConvolution (readBand edge i 0) (readBand tail 0 j) k+
      upperConvolution (readBand edge i 1) (readBand tail 1 j) k+
      upperConvolution (readBand edge i 2) (readBand tail 2 j) k

private theorem storedForwardBand_eq (width : Nat) (first r : KernelRun) (rest : List KernelRun)
    (i j : Fin 3) (k : Nat) (inside : k < width) :
    readBand (storedForwardBand width first r rest) i j k = forwardBand first r rest i j k := by
  induction rest generalizing r i j k with
  | nil => exact read_storeBand width _ i j k inside
  | cons s rest ih =>
    simp only [storedForwardBand,forwardBand,read_storeBand _ _ _ _ _ inside]
    have term (m : Fin 3) :
        upperConvolution (readBand (storeBand width (ordinaryBand r s)) i m)
          (readBand (storedForwardBand width first s rest) m j) k =
        upperConvolution (ordinaryBand r s i m) (forwardBand first s rest m j) k :=
      upperConvolution_congr_below _ _ _ _ _
        (fun n hn => read_storeBand width _ i m n (by omega)) (fun n hn => ih s m j n (by omega))
    rw [term 0,term 1,term 2]

/-- Compute a vector of consecutive coefficients using stored matrix bands. -/
def forwardRunTraceBandCoefficients (first : KernelRun) (rest : List KernelRun) (width : Nat) : Vector Int width :=
  let entries := storedForwardBand width first first rest
  Vector.ofFn fun k => readBand entries 0 0 k+readBand entries 1 1 k+readBand entries 2 2 k

/-- Each component of the stored vector gives the coefficient at its offset. -/
theorem forwardRunTraceBandCoefficients_get (first : KernelRun) (rest : List KernelRun) (width k : Nat)
    (inside : k < width) : (forwardRunTraceBandCoefficients first rest width)[k] =
      forwardRunTraceBandCoefficient first rest k := by
  simp [forwardRunTraceBandCoefficients,forwardRunTraceBandCoefficient,storedForwardBand_eq _ _ _ _ _ _ _ inside]

/-- Cap a run's copy count while retaining its generator and sign. -/
def KernelRun.capCopies (r : KernelRun) (count : Nat) : KernelRun := {r with copies := min r.copies count}

private theorem bandBridgeExponent_cap (r s : KernelRun) (d : Int) (i j : Fin 3) (k limit : Nat)
    (covered : k ≤ limit) :
    bandBridgeExponent (r.capCopies (limit+3)) (s.capCopies (limit+3)) d i j k = bandBridgeExponent r s d i j k := by
  have le : k+3 ≤ limit+3 := by omega
  simp [bandBridgeExponent,KernelRun.capCopies,leftCopies,Nat.min_assoc,Nat.min_eq_right le]

private theorem forwardBand_cap (first r : KernelRun) (rest : List KernelRun) (i j : Fin 3)
    (k limit : Nat) (covered : k ≤ limit) :
    forwardBand (first.capCopies (limit+3)) (r.capCopies (limit+3)) (rest.map fun s => s.capCopies (limit+3)) i j k =
      forwardBand first r rest i j k := by
  induction rest generalizing r i j k with
  | nil =>
    exact congrArg (referenceBridgeCoefficient r.second false i j)
      (bandBridgeExponent_cap r first (upperClosingDegreeToFirst r.second r.sign first.sign) i j k limit covered)
  | cons s rest ih =>
    have term (m : Fin 3) :
        upperConvolution (ordinaryBand (r.capCopies (limit+3)) (s.capCopies (limit+3)) i m)
          (forwardBand (first.capCopies (limit+3)) (s.capCopies (limit+3)) (rest.map fun u => u.capCopies (limit+3)) m j) k =
        upperConvolution (ordinaryBand r s i m) (forwardBand first s rest m j) k := by
      apply upperConvolution_congr_below
      · intro n hn
        exact congrArg (bridgeCoefficient (if r.second then .negative else .positive) i m)
          (bandBridgeExponent_cap r s (ordinaryBridgeDegree r.second r.sign s.sign) i m n limit (by omega))
      · intro n hn
        exact ih s m j n (by omega)
    simp only [List.map_cons,forwardBand]
    rw [term 0,term 1,term 2]

/-- Every checked offset up to `limit` is unchanged if each run is
capped at `limit+3` copies. -/
theorem forwardRunTraceBandCoefficient_cap (first : KernelRun) (rest : List KernelRun) (k limit : Nat)
    (covered : k ≤ limit) :
    forwardRunTraceBandCoefficient (first.capCopies (limit+3)) (rest.map fun s => s.capCopies (limit+3)) k =
      forwardRunTraceBandCoefficient first rest k := by
  simp only [forwardRunTraceBandCoefficient,forwardBand_cap _ _ _ _ _ _ _ covered]

private theorem forward_cycle_band (first r : KernelRun) (rest : List KernelRun)
    (alt : Alternating r rest) (hFirst : first.second = false)
    (enough : ∀ s ∈ r::rest, 2 ≤ s.copies) (k : Nat) (i j : Fin 3) :
    laurentCoefficient (cycleProduct (fifthPowerReferenceSeed .positive) first r rest i j)
      (forwardTopDegree first r rest-(k:Int)) = forwardBand first r rest i j k := by
  induction alt generalizing k i j with
  | @last r => exact closing_band_to_first r first hFirst (enough r (by simp)) k i j
  | @next r s rest diff tailAlt ih =>
    have er := enough r (by simp)
    have et (u : KernelRun) (mem : u ∈ s::rest) : 2 ≤ u.copies := enough u (List.mem_cons_of_mem _ mem)
    obtain ⟨_,tailBounds⟩ := forward_cycle_top first s rest tailAlt hFirst et
    have entry (m : Fin 3) := laurentCoefficient_mul_upper (ordinary_top r s diff er i m).1 (tailBounds m j).1 k
    have leftEq (m : Fin 3) :
        (fun n : Nat => laurentCoefficient (transfer r s i m) (ordinaryTopDegree r s-(n:Int))) = ordinaryBand r s i m :=
      funext fun n => ordinary_band r s diff er n i m
    have rightEq (m : Fin 3) :
        (fun n : Nat => laurentCoefficient (cycleProduct (fifthPowerReferenceSeed .positive) first s rest m j)
          (forwardTopDegree first s rest-(n:Int))) = forwardBand first s rest m j :=
      funext fun n => ih et n m j
    simp only [cycleProduct,forwardTopDegree,forwardBand,mul,laurentCoefficient_add]
    rw [entry 0,entry 1,entry 2,leftEq 0,leftEq 1,leftEq 2,rightEq 0,rightEq 1,rightEq 2]

/-- The number of runs on the first generator. -/
def firstGeneratorRunCount (runs : List KernelRun) : Nat := (runs.filter fun r => !r.second).length

private def closingContribution (last first : KernelRun) : Int :=
  upperClosingDegreeToFirst last.second last.sign first.sign-(if last.second then 0 else 1)

private theorem degree_with_firstRuns (first r : KernelRun) (rest : List KernelRun)
    (enough : ∀ s ∈ r::rest, 2 ≤ s.copies) :
    (rightCopies r:Int)+copiesSum rest+(leftCopies first:Int)+closingContribution (finalRun r rest) first+
      firstGeneratorRunCount (r::rest) ≤ forwardTopDegree first r rest := by
  induction rest generalizing r with
  | nil =>
    cases last : r.second <;>
      simp [firstGeneratorRunCount,last,copiesSum,forwardTopDegree,closingTopDegree,closingContribution,finalRun] <;> omega
  | cons s rest ih =>
    have et (u : KernelRun) (mem : u ∈ s::rest) : 2 ≤ u.copies := enough u (List.mem_cons_of_mem _ mem)
    have tail := ih s et
    have halves := split_copies s (et s (by simp))
    have gain : (if r.second then 0 else 1) ≤ ordinaryBridgeDegree r.second r.sign s.sign := by
      cases r.second <;> cases r.sign <;> cases s.sign <;> decide +kernel
    have count : (firstGeneratorRunCount (r::s::rest):Int) =
        (if r.second then 0 else 1)+(firstGeneratorRunCount (s::rest):Int) := by
      cases hr : r.second <;> simp [firstGeneratorRunCount,hr,Int.natCast_add,Int.add_comm]
    simp only [count,copiesSum,forwardTopDegree,ordinaryTopDegree,finalRun]
    omega

/-- Every first-generator run with an ordinary outgoing bridge contributes
at least one degree above its copy count. The closing contribution is
counted separately. -/
theorem runTraceDegreeBound_lower (first : KernelRun) (rest : List KernelRun)
    (enough : ∀ s ∈ first::rest, 2 ≤ s.copies) :
    let last := finalRun first rest
    2*((first::rest).length:Int)+upperClosingDegreeToFirst last.second last.sign first.sign+
      firstGeneratorRunCount (first::rest)-(if last.second then 0 else 1) ≤ forwardRunTraceDegreeBound first rest := by
  have atLeast : ∀ tail : List KernelRun, (∀ s ∈ tail, 2 ≤ s.copies) → 2*(tail.length:Int) ≤ copiesSum tail := by
    intro tail
    induction tail with
    | nil => simp [copiesSum]
    | cons s tail ih =>
      intro sizes
      have hs := sizes s (by simp)
      have ht := ih (fun u mem => sizes u (List.mem_cons_of_mem _ mem))
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one,copiesSum]
      omega
  have restCopies := atLeast rest (fun s mem => enough s (List.mem_cons_of_mem _ mem))
  have head := enough first (by simp)
  have halves := split_copies first head
  have lower := degree_with_firstRuns first first rest enough
  dsimp only
  simp only [forwardRunTraceDegreeBound,List.length_cons,Int.natCast_add,Int.natCast_one]
  unfold closingContribution at lower
  omega

/-- In the first-to-second order, the closing degree is four and every
first-generator run has an ordinary outgoing bridge. -/
theorem forwardRunTraceDegreeBound_lower (first : KernelRun) (rest : List KernelRun)
    (hLast : (finalRun first rest).second = true) (enough : ∀ s ∈ first::rest, 2 ≤ s.copies) :
    2*((first::rest).length:Int)+4+firstGeneratorRunCount (first::rest) ≤ forwardRunTraceDegreeBound first rest := by
  simpa [hLast,upperClosingDegreeToFirst] using runTraceDegreeBound_lower first rest enough

/-- A nonzero computed coefficient in any degree above the target bound
rules out the trace required for unit Jones. -/
theorem kernelRunsSeed_trace_ne_of_bandCoefficientToFirst (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (hFirst : first.second = false)
    (enough : ∀ s ∈ first::rest, 2 ≤ s.copies) (k : Nat)
    (above : ((first::rest).length:Int)*2+2 < forwardRunTraceDegreeBound first rest-(k:Int))
    (nonzero : forwardRunTraceBandCoefficient first rest k ≠ 0) :
    coefficient (standardTracePolynomial (kernelRunsSeed (first::rest))) ≠ coefficient [(2,-1)] := by
  intro standard
  let degree := forwardTopDegree first first rest-(k:Int)
  have bound : DegreeLE (-monomial 2) 2 := by
    apply DegreeLE.neg
    apply degreeLE_ofPolynomial
    decide
  have vanish := ((basisFactor_bound.pow (first::rest).length).mul bound) degree above
  rw [← target_trace _ standard,kernelRunsSeed,← traceProduct_scaled _ _ _ enough] at vanish
  change laurentCoefficient (trace (cycleProduct (fifthPowerReferenceSeed .positive) first first rest))
    (forwardTopDegree first first rest-(k:Int)) = 0 at vanish
  have band := forward_cycle_band first first rest alt hFirst enough k
  simp only [trace,laurentCoefficient_add,band 0 0,band 1 1,band 2 2] at vanish
  exact nonzero vanish

/-- The upper-band obstruction specialized to the first-to-second order. -/
theorem kernelRunsSeed_trace_ne_of_forwardBandCoefficient (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (hFirst : first.second = false) (_hLast : (finalRun first rest).second = true)
    (enough : ∀ s ∈ first::rest, 2 ≤ s.copies) (k : Nat)
    (above : ((first::rest).length:Int)*2+2 < forwardRunTraceDegreeBound first rest-(k:Int))
    (nonzero : forwardRunTraceBandCoefficient first rest k ≠ 0) :
    coefficient (standardTracePolynomial (kernelRunsSeed (first::rest))) ≠ coefficient [(2,-1)] :=
  kernelRunsSeed_trace_ne_of_bandCoefficientToFirst first rest alt hFirst enough k above nonzero

private def lowerLeft (r : KernelRun) : Nat := lowerIncomingCopies r.second r.sign
private def lowerRight (r : KernelRun) : Nat := r.copies-lowerLeft r

private theorem lowerLeft_le_two (r : KernelRun) : lowerLeft r ≤ 2 := by
  obtain ⟨side,s,n⟩ := r
  change lowerIncomingCopies side s ≤ 2
  cases side <;> cases s <;> decide

private theorem lower_split (r : KernelRun) (enough : 2 ≤ r.copies) : lowerLeft r+lowerRight r = r.copies := by
  have := lowerLeft_le_two r
  unfold lowerRight
  omega

private def lowerEnter (r : KernelRun) : Matrix Laurent :=
  mul (reciprocalMatrix (runBasis r.second)) (diagonalPower r.sign.flip (lowerLeft r))

private def lowerExit (r : KernelRun) : Matrix Laurent :=
  mul (diagonalPower r.sign.flip (lowerRight r)) (reciprocalMatrix (runDualBasis r.second))

private def lowerTransfer (r s : KernelRun) : Matrix Laurent := mul (lowerExit r) (lowerEnter s)

private def lowerClosing (r first : KernelRun) : Matrix Laurent :=
  mul (lowerExit r) (mul (reciprocalMatrix (wordMatrix (fifthPowerReferenceSeed .positive))) (lowerEnter first))

private def lowerCycle (first r : KernelRun) : List KernelRun → Matrix Laurent
  | [] => lowerClosing r first
  | next::rest => mul (lowerTransfer r next) (lowerCycle first next rest)

private def lowerBlocks : List KernelRun → Matrix Laurent
  | [] => identity
  | r::rest => mul (mul (lowerEnter r) (lowerExit r)) (lowerBlocks rest)

private theorem lowerCycle_form (first r : KernelRun) (rest : List KernelRun) :
    lowerCycle first r rest = mul (lowerExit r)
      (mul (lowerBlocks rest) (mul (reciprocalMatrix (wordMatrix (fifthPowerReferenceSeed .positive))) (lowerEnter first))) := by
  induction rest generalizing r with
  | nil => simp [lowerCycle,lowerClosing,lowerBlocks,identity_mul]
  | cons s rest ih => simp [lowerCycle,lowerBlocks,lowerTransfer,ih,mul_assoc]

private theorem lowerBlock_eval (r : KernelRun) (enough : 2 ≤ r.copies) :
    mul (lowerEnter r) (lowerExit r) = scale (reciprocal basisFactor) (reciprocalMatrix (wordMatrix r.word)) := by
  have action := congrArg reciprocalMatrix (power_basis r.second r.sign r.copies)
  simp only [reciprocalMatrix_mul,reciprocalMatrix_diagonalPower] at action
  change mul (reciprocalMatrix (wordMatrix r.word)) (reciprocalMatrix (runBasis r.second)) = _ at action
  have cancel := congrArg reciprocalMatrix (runBasis_cancel r.second)
  simp only [reciprocalMatrix_mul,reciprocalMatrix_scale,reciprocalMatrix_identity] at cancel
  calc
    _ = mul (mul (reciprocalMatrix (runBasis r.second)) (diagonalPower r.sign.flip r.copies))
        (reciprocalMatrix (runDualBasis r.second)) := by
      unfold lowerEnter lowerExit
      rw [mul_assoc,← mul_assoc (diagonalPower r.sign.flip (lowerLeft r)),diagonalPower_add,lower_split r enough]
      simp only [mul_assoc]
    _ = _ := by rw [← action,mul_assoc,cancel,scale_mul_right,mul_identity]

private theorem lowerBlocks_eq (runs : List KernelRun) (enough : ∀ r ∈ runs, 2 ≤ r.copies) :
    lowerBlocks runs = scale ((reciprocal basisFactor)^runs.length) (reciprocalMatrix (wordMatrix (kernelRunsWord runs))) := by
  induction runs with
  | nil =>
    simp [lowerBlocks,kernelRunsWord,wordMatrix_nil,reciprocalMatrix_identity,Semiring.pow_zero]
    funext i j
    exact (Semiring.one_mul _).symm
  | cons r rest ih =>
    rw [lowerBlocks,lowerBlock_eval r (enough r (by simp)),ih (fun s mem => enough s (List.mem_cons_of_mem _ mem)),
      scale_mul_left,scale_mul_right,kernelRunsWord,wordMatrix_append,reciprocalMatrix_mul,List.length_cons,Semiring.pow_succ]
    funext i j
    simp only [scale]
    grind only

private theorem lowerCycle_scaled (first : KernelRun) (rest : List KernelRun)
    (enough : ∀ r ∈ first::rest, 2 ≤ r.copies) :
    trace (lowerCycle first first rest) =
      (reciprocal basisFactor)^(first::rest).length*reciprocal (trace (wordMatrix (kernelRunsSeed (first::rest)))) := by
  let ref := reciprocalMatrix (wordMatrix (fifthPowerReferenceSeed .positive))
  have traceEq : trace (lowerCycle first first rest) = trace (mul (lowerBlocks (first::rest)) ref) := by
    rw [lowerCycle_form]
    calc
      _ = trace (mul (mul (mul (lowerExit first) (lowerBlocks rest)) ref) (lowerEnter first)) := by
        simp [ref,mul_assoc]
      _ = _ := by rw [trace_mul_comm]; simp [lowerBlocks,mul_assoc]
  rw [traceEq,lowerBlocks_eq _ enough,scale_mul_left,trace_scale,kernelRunsSeed,wordMatrix_append,
    reciprocalMatrix_trace,reciprocalMatrix_mul]

private def lowerEdgeDegree (r s : KernelRun) (d : Int) : Int := (lowerRight r:Int)+d+(lowerLeft s:Int)

private def lowerBandExponent (r s : KernelRun) (d : Int) (i j : Fin 3) (k : Nat) : Int :=
  d+(1-direction r.sign.flip i)*((min r.copies (k+3)-lowerLeft r:Nat):Int)+
    (1-direction s.sign.flip j)*(lowerLeft s:Int)-(k:Int)

private theorem weighted_reciprocal_bridge (p : Matrix Laurent) (r s : KernelRun) (d : Int)
    (enough : 2 ≤ r.copies) (i j : Fin 3)
    (bound : DegreeLE (p i j) (d+(1-direction r.sign.flip i)*(2-(lowerLeft r:Int))+
      (1-direction s.sign.flip j)*(lowerLeft s:Int))) :
    let weighted := mul (mul (diagonalPower r.sign.flip (lowerRight r)) p) (diagonalPower s.sign.flip (lowerLeft s))
    DegreeLE (weighted i j) (lowerEdgeDegree r s d) ∧
      ∀ k : Nat, laurentCoefficient (weighted i j) (lowerEdgeDegree r s d-(k:Int)) =
        laurentCoefficient (p i j) (lowerBandExponent r s d i j k) := by
  let left := fun l => direction r.sign.flip l*(lowerRight r:Int)
  let right := fun m => direction s.sign.flip m*(lowerLeft s:Int)
  have align (k : Nat) : lowerEdgeDegree r s d-(k:Int)-left i-right j =
      d+(1-direction r.sign.flip i)*(lowerRight r:Int)+(1-direction s.sign.flip j)*(lowerLeft s:Int)-(k:Int) := by
    simp only [lowerEdgeDegree,left,right]
    grind only
  have split := lower_split r enough
  have weight := weight_direction_le_one r.sign.flip i
  have out := Int.mul_le_mul_of_nonneg_left (show 2-(lowerLeft r:Int) ≤ (lowerRight r:Int) by omega)
    (show 0 ≤ 1-direction r.sign.flip i by omega)
  have bounded : DegreeLE (p i j) (lowerEdgeDegree r s d-left i-right j) := by
    have a := align 0
    simp only [Int.natCast_zero,Int.sub_zero] at a
    rw [a]
    exact bound.mono (by omega)
  refine ⟨?_,fun k => ?_⟩
  · exact (weighted_coefficient_at_bound p left right (lowerEdgeDegree r s d) i j bounded).1
  · have coef := weighted_coefficient_at p left right (lowerEdgeDegree r s d-(k:Int)) i j
    rw [align k] at coef
    exact coef.trans (cap_weighted_coefficient (p i j) d _ _ r.copies (lowerLeft r) k enough
      (lowerLeft_le_two r) (by omega) bound)

private def lowerOrdinaryDegree (r s : KernelRun) : Int := lowerEdgeDegree r s (reciprocalOrdinaryDegree r.second r.sign s.sign)
private def lowerClosingDegree (r s : KernelRun) : Int := lowerEdgeDegree r s (reciprocalClosingDegreeToFirst r.second r.sign s.sign)

private def lowerOrdinaryBand (r s : KernelRun) (i j : Fin 3) (k : Nat) : Int :=
  bridgeCoefficient (if r.second then .negative else .positive) i j
    (-(lowerBandExponent r s (reciprocalOrdinaryDegree r.second r.sign s.sign) i j k))

private def lowerClosingBand (r s : KernelRun) (i j : Fin 3) (k : Nat) : Int :=
  referenceBridgeCoefficient r.second false i j (-(lowerBandExponent r s (reciprocalClosingDegreeToFirst r.second r.sign s.sign) i j k))

private theorem lowerOrdinary_sound (r s : KernelRun) (different : r.second ≠ s.second) (enough : 2 ≤ r.copies)
    (i j : Fin 3) : DegreeLE (lowerTransfer r s i j) (lowerOrdinaryDegree r s) ∧
      ∀ k : Nat, laurentCoefficient (lowerTransfer r s i j) (lowerOrdinaryDegree r s-(k:Int)) =
        lowerOrdinaryBand r s i j k := by
  have next : s.second = !r.second := by cases h : r.second <;> cases k : s.second <;> simp_all
  let sg : Sign := if r.second then .negative else .positive
  let d := reciprocalOrdinaryDegree r.second r.sign s.sign
  have sound := weighted_reciprocal_bridge (reciprocalMatrix (bridge sg)) r s d enough i j
    (by simpa [lowerLeft,next,d,reciprocalMatrix,sg] using ordinary_reciprocal_twoCopy_upper r.second r.sign s.sign i j)
  have matrix : reciprocalMatrix (bridge sg) = mul (reciprocalMatrix (runDualBasis r.second))
      (reciprocalMatrix (runBasis s.second)) := by rw [show bridge sg = _ from (runBridge _ _ different).symm,reciprocalMatrix_mul]
  have edgeEq : lowerTransfer r s = mul (mul (diagonalPower r.sign.flip (lowerRight r)) (reciprocalMatrix (bridge sg)))
      (diagonalPower s.sign.flip (lowerLeft s)) := by simp [lowerTransfer,lowerEnter,lowerExit,matrix,mul_assoc]
  rw [edgeEq]
  refine ⟨sound.1,fun k => (sound.2 k).trans ?_⟩
  rw [lowerOrdinaryBand,bridgeCoefficient_eq,reciprocalMatrix,laurentCoefficient_reciprocal]

private theorem lowerClosing_sound (r s : KernelRun) (hFirst : s.second = false)
    (enough : 2 ≤ r.copies) (i j : Fin 3) : DegreeLE (lowerClosing r s i j) (lowerClosingDegree r s) ∧
      ∀ k : Nat, laurentCoefficient (lowerClosing r s i j) (lowerClosingDegree r s-(k:Int)) =
        lowerClosingBand r s i j k := by
  let d := reciprocalClosingDegreeToFirst r.second r.sign s.sign
  have sound := weighted_reciprocal_bridge (reciprocalMatrix (referenceBridge r.second false)) r s d enough i j
    (by simpa [lowerLeft,hFirst,d,reciprocalMatrix] using closing_to_first_reciprocal_twoCopy_upper r.second r.sign s.sign i j)
  have matrix : reciprocalMatrix (referenceBridge r.second false) = mul (reciprocalMatrix (runDualBasis r.second))
      (mul (reciprocalMatrix (wordMatrix (fifthPowerReferenceSeed .positive))) (reciprocalMatrix (runBasis s.second))) := by
    rw [← hFirst,← runReferenceBridge,reciprocalMatrix_mul,reciprocalMatrix_mul]
  have edgeEq : lowerClosing r s = mul (mul (diagonalPower r.sign.flip (lowerRight r))
      (reciprocalMatrix (referenceBridge r.second false))) (diagonalPower s.sign.flip (lowerLeft s)) := by
    simp [lowerClosing,lowerEnter,lowerExit,matrix,mul_assoc]
  rw [edgeEq]
  refine ⟨sound.1,fun k => (sound.2 k).trans ?_⟩
  rw [lowerClosingBand,referenceBridgeCoefficient_eq,reciprocalMatrix,laurentCoefficient_reciprocal]

private def lowerCycleDegree (first r : KernelRun) : List KernelRun → Int
  | [] => lowerClosingDegree r first
  | next::rest => lowerOrdinaryDegree r next + lowerCycleDegree first next rest

private def storedLowerBand (width : Nat) (first r : KernelRun) : List KernelRun → StoredBand width
  | [] => storeBand width (lowerClosingBand r first)
  | next::rest =>
    let edge := storeBand width (lowerOrdinaryBand r next)
    let tail := storedLowerBand width first next rest
    storeBand width fun i j k =>
      upperConvolution (readBand edge i 0) (readBand tail 0 j) k+
      upperConvolution (readBand edge i 1) (readBand tail 1 j) k+
      upperConvolution (readBand edge i 2) (readBand tail 2 j) k

private theorem storedLowerBand_sound (width : Nat) (first r : KernelRun) (rest : List KernelRun)
    (alt : Alternating r rest) (hFirst : first.second = false)
    (enough : ∀ s ∈ r::rest, 2 ≤ s.copies) : ∀ i j,
      DegreeLE (lowerCycle first r rest i j) (lowerCycleDegree first r rest) ∧
      ∀ k < width, laurentCoefficient (lowerCycle first r rest i j) (lowerCycleDegree first r rest-(k:Int)) =
        readBand (storedLowerBand width first r rest) i j k := by
  induction alt with
  | @last r =>
    intro i j
    have close := lowerClosing_sound r first hFirst (enough r (by simp)) i j
    exact ⟨close.1,fun k inside => (close.2 k).trans (read_storeBand width _ i j k inside).symm⟩
  | @next r s rest diff _ ih =>
    have edge := lowerOrdinary_sound r s diff (enough r (by simp))
    have tail := ih (fun a mem => enough a (List.mem_cons_of_mem _ mem))
    intro i j
    refine ⟨matrix_product_degreeLE (fun i j => (edge i j).1) (fun i j => (tail i j).1) i j,?_⟩
    intro k inside
    have term (m : Fin 3) :
        laurentCoefficient (lowerTransfer r s i m*lowerCycle first s rest m j)
          (lowerOrdinaryDegree r s+lowerCycleDegree first s rest-(k:Int)) =
        upperConvolution (readBand (storeBand width (lowerOrdinaryBand r s)) i m)
          (readBand (storedLowerBand width first s rest) m j) k := by
      rw [laurentCoefficient_mul_upper (edge i m).1 (tail m j).1]
      apply upperConvolution_congr_below
      · intro n hn
        exact ((edge i m).2 n).trans (read_storeBand width _ i m n (by omega)).symm
      · intro n hn
        exact (tail m j).2 n (by omega)
    simp only [lowerCycle,lowerCycleDegree,mul,laurentCoefficient_add,storedLowerBand,
      read_storeBand _ _ _ _ _ inside,term 0,term 1,term 2]

/-- The selected upper degree for the reciprocal trace after clearing
one basis factor per run. Its negative is a lower bound for the original trace. -/
def forwardRunTraceReciprocalDegreeBound (first : KernelRun) (rest : List KernelRun) : Int :=
  lowerCycleDegree first first rest

/-- Read the consecutive lower coefficients starting at the selected
lower degree bound of the cleared trace. -/
def forwardRunTraceLowerCoefficients (first : KernelRun) (rest : List KernelRun) (width : Nat) : Vector Int width :=
  let entries := storedLowerBand width first first rest
  Vector.ofFn fun k => readBand entries 0 0 k+readBand entries 1 1 k+readBand entries 2 2 k

private theorem lowerBandExponent_cap (r s : KernelRun) (d : Int) (i j : Fin 3) (width k : Nat)
    (inside : k < width) :
    lowerBandExponent (r.capCopies (width+2)) (s.capCopies (width+2)) d i j k = lowerBandExponent r s d i j k := by
  have le : k+3 ≤ width+2 := by omega
  simp [lowerBandExponent,KernelRun.capCopies,lowerLeft,Nat.min_assoc,Nat.min_eq_right le]

private theorem storedLowerBand_cap (width : Nat) (first r : KernelRun) (rest : List KernelRun)
    (i j : Fin 3) (k : Nat) (inside : k < width) :
    readBand (storedLowerBand width (first.capCopies (width+2)) (r.capCopies (width+2))
      (rest.map fun s => s.capCopies (width+2))) i j k = readBand (storedLowerBand width first r rest) i j k := by
  induction rest generalizing r i j k with
  | nil =>
    simp only [List.map_nil,storedLowerBand,read_storeBand _ _ _ _ _ inside,lowerClosingBand,KernelRun.capCopies]
    exact congrArg (fun e => referenceBridgeCoefficient r.second false i j (-e))
      (lowerBandExponent_cap r first (reciprocalClosingDegreeToFirst r.second r.sign first.sign) i j width k inside)
  | cons s rest ih =>
    let cap := fun r : KernelRun => r.capCopies (width+2)
    simp only [List.map_cons,storedLowerBand,read_storeBand _ _ _ _ _ inside]
    have term (m : Fin 3) :
        upperConvolution (readBand (storeBand width (lowerOrdinaryBand (cap r) (cap s))) i m)
          (readBand (storedLowerBand width (cap first) (cap s) (rest.map cap)) m j) k =
        upperConvolution (readBand (storeBand width (lowerOrdinaryBand r s)) i m)
          (readBand (storedLowerBand width first s rest) m j) k := by
      apply upperConvolution_congr_below
      · intro n hn
        have hn' : n < width := by omega
        rw [read_storeBand _ _ _ _ _ hn',read_storeBand _ _ _ _ _ hn']
        exact congrArg (fun e => bridgeCoefficient (if r.second then .negative else .positive) i m (-e))
          (lowerBandExponent_cap r s (reciprocalOrdinaryDegree r.second r.sign s.sign) i m width n hn')
      · intro n hn
        exact ih s m j n (by omega)
    rw [term 0,term 1,term 2]

/-- The selected lower band of width `width` uses only copy counts
up to `width+2`. -/
theorem forwardRunTraceLowerCoefficients_cap (first : KernelRun) (rest : List KernelRun) (width : Nat) :
    let cap := fun r : KernelRun => r.capCopies (width+2)
    forwardRunTraceLowerCoefficients (cap first) (rest.map cap) width = forwardRunTraceLowerCoefficients first rest width := by
  apply Vector.ext
  intro k inside
  simp only [forwardRunTraceLowerCoefficients,Vector.getElem_ofFn,storedLowerBand_cap _ _ _ _ _ _ _ inside]

private theorem lower_degree_with_firstRuns (first r : KernelRun) (rest : List KernelRun)
    (enough : ∀ s ∈ r::rest, 2 ≤ s.copies) :
    (lowerRight r:Int)+copiesSum rest+(lowerLeft first:Int)-(rest.length:Int)-firstGeneratorRunCount (r::rest)-2 ≤
      lowerCycleDegree first r rest := by
  induction rest generalizing r with
  | nil =>
    have closing : -(firstGeneratorRunCount [r]:Int)-2 ≤ reciprocalClosingDegreeToFirst r.second r.sign first.sign := by
      cases h : r.second <;> cases r.sign <;> cases first.sign <;>
        simp [firstGeneratorRunCount,h,reciprocalClosingDegreeToFirst,reciprocalClosingDegree] <;> decide
    simp only [copiesSum,lowerCycleDegree,lowerClosingDegree,lowerEdgeDegree,List.length_nil,Int.natCast_zero]
    omega
  | cons s rest ih =>
    have et (u : KernelRun) (mem : u ∈ s::rest) : 2 ≤ u.copies := enough u (List.mem_cons_of_mem _ mem)
    have tail := ih s et
    have halves := lower_split s (et s (by simp))
    have gain : -1-(if r.second then 0 else 1) ≤ reciprocalOrdinaryDegree r.second r.sign s.sign := by
      cases r.second <;> cases r.sign <;> cases s.sign <;> decide +kernel
    have count : (firstGeneratorRunCount (r::s::rest):Int) =
        (if r.second then 0 else 1)+(firstGeneratorRunCount (s::rest):Int) := by
      cases hr : r.second <;> simp [firstGeneratorRunCount,hr,Int.natCast_add,Int.add_comm]
    simp only [count,copiesSum,lowerCycleDegree,lowerOrdinaryDegree,lowerEdgeDegree,List.length_cons,
      Int.natCast_add,Int.natCast_one]
    omega

/-- Each reciprocal ordinary bridge costs at most one degree on the
second generator or two on the first. -/
theorem runTraceReciprocalDegreeBound_lower (first : KernelRun) (rest : List KernelRun)
    (enough : ∀ s ∈ first::rest, 2 ≤ s.copies) :
    ((first::rest).length:Int)-firstGeneratorRunCount (first::rest)-1 ≤ forwardRunTraceReciprocalDegreeBound first rest := by
  have atLeast : ∀ tail : List KernelRun, (∀ s ∈ tail, 2 ≤ s.copies) → 2*(tail.length:Int) ≤ copiesSum tail := by
    intro tail
    induction tail with
    | nil => simp [copiesSum]
    | cons s tail ih =>
      intro sizes
      have hs := sizes s (by simp)
      have ht := ih (fun u mem => sizes u (List.mem_cons_of_mem _ mem))
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one,copiesSum]
      omega
  have restCopies := atLeast rest (fun s mem => enough s (List.mem_cons_of_mem _ mem))
  have head := enough first (by simp)
  have halves := lower_split first head
  have lower := lower_degree_with_firstRuns first first rest enough
  simp only [forwardRunTraceReciprocalDegreeBound,List.length_cons,Int.natCast_add,Int.natCast_one]
  omega

/-- The reciprocal bound specialized to the first-to-second order. -/
theorem forwardRunTraceReciprocalDegreeBound_lower (first : KernelRun) (rest : List KernelRun)
    (_hLast : (finalRun first rest).second = true) (enough : ∀ s ∈ first::rest, 2 ≤ s.copies) :
    ((first::rest).length:Int)-firstGeneratorRunCount (first::rest)-1 ≤ forwardRunTraceReciprocalDegreeBound first rest :=
  runTraceReciprocalDegreeBound_lower first rest enough

/-- For the reference trace, all lower coefficients strictly below the
target's lower degree vanish. -/
theorem kernelRunsSeed_lowerCoefficient_zeroToFirst (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (hFirst : first.second = false)
    (enough : ∀ s ∈ first::rest, 2 ≤ s.copies) (width k : Nat) (inside : k < width)
    (above : -2 < forwardRunTraceReciprocalDegreeBound first rest-(k:Int))
    (standard : coefficient (standardTracePolynomial (kernelRunsSeed (first::rest))) = coefficient [(2,-1)]) :
    (forwardRunTraceLowerCoefficients first rest width)[k] = 0 := by
  let degree := lowerCycleDegree first first rest-(k:Int)
  have bound : DegreeLE (-monomial (-2)) (-2) := by
    apply DegreeLE.neg
    apply degreeLE_ofPolynomial
    decide
  have scaled := (reciprocal_basisFactor_bound.pow (first::rest).length).mul bound
  have strict : -2 < degree := above
  have vanish := scaled degree (by simpa only [Int.zero_mul,Int.mul_zero,Int.zero_add] using strict)
  have target : reciprocal (trace (wordMatrix (kernelRunsSeed (first::rest)))) = -monomial (-2) := by
    rw [target_trace _ standard,reciprocal_neg,reciprocal_monomial]
  rw [← target,← lowerCycle_scaled first rest enough] at vanish
  change laurentCoefficient (trace (lowerCycle first first rest)) (lowerCycleDegree first first rest-(k:Int)) = 0 at vanish
  have sound := storedLowerBand_sound width first first rest alt hFirst enough
  simp only [trace,laurentCoefficient_add,(sound 0 0).2 k inside,(sound 1 1).2 k inside,(sound 2 2).2 k inside] at vanish
  simpa [forwardRunTraceLowerCoefficients] using vanish

/-- The lower-band obstruction specialized to the first-to-second order. -/
theorem kernelRunsSeed_lowerCoefficient_zero (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (hFirst : first.second = false) (_hLast : (finalRun first rest).second = true)
    (enough : ∀ s ∈ first::rest, 2 ≤ s.copies) (width k : Nat) (inside : k < width)
    (above : -2 < forwardRunTraceReciprocalDegreeBound first rest-(k:Int))
    (standard : coefficient (standardTracePolynomial (kernelRunsSeed (first::rest))) = coefficient [(2,-1)]) :
    (forwardRunTraceLowerCoefficients first rest width)[k] = 0 :=
  kernelRunsSeed_lowerCoefficient_zeroToFirst first rest alt hFirst enough width k inside above standard

private theorem cap_right_le (copies cap incoming : Nat) :
    ((min copies cap-incoming:Nat):Int) ≤ ((copies-incoming:Nat):Int) := by
  have := Nat.min_le_left copies cap
  omega

private theorem forwardTopDegree_cap_le (first r : KernelRun) (rest : List KernelRun) (cap : Nat) :
    forwardTopDegree (first.capCopies cap) (r.capCopies cap) (rest.map fun s => s.capCopies cap) ≤
      forwardTopDegree first r rest := by
  induction rest generalizing r with
  | nil =>
    have h := cap_right_le r.copies cap (leftCopies r)
    simp only [List.map_nil,forwardTopDegree,closingTopDegree,rightCopies,leftCopies,KernelRun.capCopies] at h ⊢
    omega
  | cons s rest ih =>
    have h := cap_right_le r.copies cap (leftCopies r)
    have tail := ih s
    simp only [List.map_cons,forwardTopDegree,ordinaryTopDegree,rightCopies,leftCopies,KernelRun.capCopies] at h ⊢
    exact Int.add_le_add (by omega) tail

private theorem lowerCycleDegree_cap_le (first r : KernelRun) (rest : List KernelRun) (cap : Nat) :
    lowerCycleDegree (first.capCopies cap) (r.capCopies cap) (rest.map fun s => s.capCopies cap) ≤
      lowerCycleDegree first r rest := by
  induction rest generalizing r with
  | nil =>
    have h := cap_right_le r.copies cap (lowerLeft r)
    simp only [List.map_nil,lowerCycleDegree,lowerClosingDegree,lowerEdgeDegree,lowerRight,lowerLeft,KernelRun.capCopies] at h ⊢
    omega
  | cons s rest ih =>
    have h := cap_right_le r.copies cap (lowerLeft r)
    have tail := ih s
    simp only [List.map_cons,lowerCycleDegree,lowerOrdinaryDegree,lowerEdgeDegree,lowerRight,lowerLeft,
      KernelRun.capCopies] at h ⊢
    exact Int.add_le_add (by omega) tail

/-- The selected upper degree cannot increase when capping the runs. -/
theorem forwardRunTraceDegreeBound_cap_le (first : KernelRun) (rest : List KernelRun) (cap : Nat) :
    forwardRunTraceDegreeBound (first.capCopies cap) (rest.map fun s => s.capCopies cap) ≤
      forwardRunTraceDegreeBound first rest := forwardTopDegree_cap_le first first rest cap

/-- The reciprocal upper degree also cannot increase when capping the runs. -/
theorem forwardRunTraceReciprocalDegreeBound_cap_le (first : KernelRun) (rest : List KernelRun) (cap : Nat) :
    forwardRunTraceReciprocalDegreeBound (first.capCopies cap) (rest.map fun s => s.capCopies cap) ≤
      forwardRunTraceReciprocalDegreeBound first rest := lowerCycleDegree_cap_le first first rest cap

private theorem finalRun_mem (first : KernelRun) (rest : List KernelRun) : finalRun first rest ∈ first::rest := by
  induction rest generalizing first with
  | nil => simp [finalRun]
  | cons r rest ih => exact List.mem_cons_of_mem _ (ih r)

/-- No alternating product with compatible endpoints and at least three
copies in each run has the standard trace required of a unit-Jones
normalized fifth power. -/
theorem kernelRunsSeed_trace_ne_of_three_le (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ s ∈ first::rest, 3 ≤ s.copies) :
    coefficient (standardTracePolynomial (kernelRunsSeed (first::rest))) ≠ coefficient [(2,-1)] := by
  exact trace_ne_of_closing (fifthPowerReferenceSeed .positive) first rest alt
    (closing_leading_row _ first compatible (large _ (finalRun_mem first rest))) large

/-- A terminal first-generator run of magnitude one or two can be
absorbed into the closing transition when the long part starts with the
first generator and ends with the second. -/
theorem kernelRunsSeed_shortEnd_trace_ne (first : KernelRun) (rest : List KernelRun) (s : Sign) (n : Nat)
    (alt : Alternating first rest) (start : first.second = false) (last : (finalRun first rest).second = true)
    (large : ∀ r ∈ first::rest, 3 ≤ r.copies) (short : n = 1 ∨ n = 2) :
    coefficient (standardTracePolynomial (kernelRunsSeed ((first::rest)++[⟨false,s,n⟩]))) ≠ coefficient [(2,-1)] := by
  have obstruction := trace_ne_of_closing (firstRemainderWord s n) first rest alt
    (remainder_closing_leading_row _ first s n short last start (large _ (finalRun_mem first rest))) large
  have form : kernelRunsSeed ((first::rest)++[⟨false,s,n⟩]) = kernelRunsWord (first::rest)++firstRemainderWord s n := by
    rw [kernelRunsSeed,kernelRunsWord_append,List.append_assoc]
    simp [kernelRunsWord,KernelRun.word,kernelWord,firstRemainderWord]
  rwa [form]

private theorem secondPower_generated (s : Sign) (n : Nat) :
    GeneratedFoldKernel (ArtinWord.ofWord (List.replicate n (foldKernelSecondWord s)).flatten) := by
  induction n with
  | zero => exact .one
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ArtinWord.ofWord_append,ofWord_foldKernelSecondWord]
    cases s
    · exact .mul .second ih
    · exact .mul (.inv .second) ih

private theorem KernelRun.generated (r : KernelRun) : GeneratedFoldKernel (ArtinWord.ofWord r.word) := by
  obtain ⟨second,s,n⟩ := r
  cases second
  · exact foldKernelFirstWord_power_generated s n
  · exact secondPower_generated s n

private theorem runs_generated (runs : List KernelRun) : GeneratedFoldKernel (ArtinWord.ofWord (kernelRunsWord runs)) := by
  induction runs with
  | nil => exact .one
  | cons r rest ih =>
    rw [kernelRunsWord,ArtinWord.ofWord_append]
    exact .mul r.generated ih

private theorem not_unit_of_run_trace (v : BraidWord 3) (runs : List KernelRun)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (kernelRunsSeed runs))
    (obstruction : coefficient (standardTracePolynomial (kernelRunsSeed runs)) ≠ coefficient [(2,-1)]) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  let seed := kernelRunsSeed runs
  have cyclic : ArtinWord.Cyclic (ArtinWord.ofWord v) (ArtinWord.ofWord seed) := factor ▸ .refl _
  have move := signedFullTwist_power_markov_of_cyclic cyclic (-2) 5
  intro unit
  have seedUnit := (jonesCoefficient_markov move).symm.trans unit
  have trace := (normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor
    .positive seed (runs_generated runs) (ArtinWord.ofWord_append _ _)).mp seedUnit
  exact obstruction trace

/-- The trace obstruction also excludes any Artin representative of such
an alternating factor from the positive unit-Jones normalized fifth powers. -/
theorem normalized_fifthPower_not_unitJones_of_three_plus_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ s ∈ first::rest, 3 ≤ s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (kernelRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  exact not_unit_of_run_trace v (first::rest) factor
    (kernelRunsSeed_trace_ne_of_three_le first rest alt compatible large)

/-- The short terminal run obstruction is invariant under choosing a
representative of the same Artin class. -/
theorem normalized_fifthPower_not_unitJones_of_short_final_run
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (s : Sign) (n : Nat)
    (alt : Alternating first rest) (start : first.second = false) (last : (finalRun first rest).second = true)
    (large : ∀ r ∈ first::rest, 3 ≤ r.copies) (short : n = 1 ∨ n = 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (kernelRunsSeed ((first::rest)++[⟨false,s,n⟩]))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  not_unit_of_run_trace v _ factor (kernelRunsSeed_shortEnd_trace_ne first rest s n alt start last large short)

/-- Mirroring a negative normalized fifth power preserves unit Jones and
turns its seed into the one used for positive normalized powers. -/
theorem normalized_fifthPower_mirror_unit (v : BraidWord 3)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 (v.map Crossing.mirror)).flatten⟩ =
      oneCoefficient := by
  let source : Braid := ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩
  let target : Braid := ⟨3,addSignedFullTwists (-2) (List.replicate 5 (v.map Crossing.mirror)).flatten⟩
  have move : MarkovEquivalent source.mirror target := mirror_doubleFullTwist_power v 5
  have mirrorUnit : jonesCoefficient source.mirror = oneCoefficient := by
    funext j
    have reflection := ThreeStrand.jonesCoefficient_mirror source.word j
    change jonesCoefficient source.mirror j = jonesCoefficient source (-j) at reflection
    rw [reflection,congrFun unit (-j)]
    simp [oneCoefficient]
  exact (jonesCoefficient_markov move).symm.trans mirrorUnit

/-- The same exclusion applies to the negative reference with the mirrored
kernel generators. -/
theorem normalized_fifthPower_not_unitJones_of_mirrored_three_plus_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ s ∈ first::rest, 3 ≤ s.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (kernelRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  exact normalized_fifthPower_not_unitJones_of_three_plus_kernel_runs (v.map Crossing.mirror)
    first rest alt compatible large factor (normalized_fifthPower_mirror_unit v unit)

theorem kernelRunsSeed_trace_ne (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ s ∈ first::rest, 6 ≤ s.copies) :
    coefficient (standardTracePolynomial (kernelRunsSeed (first::rest))) ≠ coefficient [(2,-1)] :=
  kernelRunsSeed_trace_ne_of_three_le first rest alt compatible (fun s mem => Nat.le_trans (by decide) (large s mem))

theorem normalized_fifthPower_not_unitJones_of_long_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ s ∈ first::rest, 6 ≤ s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (kernelRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_three_plus_kernel_runs v first rest alt compatible
    (fun s mem => Nat.le_trans (by decide) (large s mem)) factor

theorem normalized_fifthPower_not_unitJones_of_mirrored_long_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ s ∈ first::rest, 6 ≤ s.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (kernelRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_mirrored_three_plus_kernel_runs v first rest alt compatible
    (fun s mem => Nat.le_trans (by decide) (large s mem)) factor

private def packedBandRadix : Int := 32
private def packedBandModulus (width : Nat) : Int := packedBandRadix^width

private abbrev PackedBandMatrix := Vector (Vector Int 3) 3

private def rawPackedBand (width : Nat) (edge : Matrix (Nat → Int)) : PackedBandMatrix :=
  Vector.ofFn fun i => Vector.ofFn fun j => packCoefficients packedBandRadix width (edge i j)

private def readPackedBand (band : PackedBandMatrix) (i j : Fin 3) : Int :=
  band[i.val][j.val]

private def reducePackedBand (width : Nat) (band : PackedBandMatrix) : PackedBandMatrix :=
  Vector.ofFn fun i => Vector.ofFn fun j => readPackedBand band i j % packedBandModulus width

private def storePackedBand (width : Nat) (edge : Matrix (Nat → Int)) : PackedBandMatrix :=
  reducePackedBand width (rawPackedBand width edge)

private theorem read_storePackedBand (width : Nat) (edge : Matrix (Nat → Int)) (i j : Fin 3) :
    readPackedBand (storePackedBand width edge) i j =
      packCoefficients packedBandRadix width (edge i j) % packedBandModulus width := by
  simp [readPackedBand,storePackedBand,reducePackedBand,rawPackedBand]

private theorem reducePackedBand_raw (width n : Nat) (le : width ≤ n) (edge : Matrix (Nat → Int)) :
    reducePackedBand width (rawPackedBand n edge) = storePackedBand width edge := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simpa only [reducePackedBand,rawPackedBand,readPackedBand,storePackedBand,Vector.getElem_ofFn,packedBandModulus] using
    packCoefficients_emod_of_le packedBandRadix width n (edge ⟨i,hi⟩ ⟨j,hj⟩) le

-- A zero in a bridge matrix need not evaluate the corresponding tail entry.
private def packedBandProduct (a b : Int) : Int :=
  if a = 0 then 0 else a*b

private theorem packedBandProduct_eq (a b : Int) : packedBandProduct a b = a*b := by
  unfold packedBandProduct
  split <;> simp_all

private def mulPackedBand (width : Nat) (a b : PackedBandMatrix) : PackedBandMatrix :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (packedBandProduct (readPackedBand a i 0) (readPackedBand b 0 j)+
     packedBandProduct (readPackedBand a i 1) (readPackedBand b 1 j)+
     packedBandProduct (readPackedBand a i 2) (readPackedBand b 2 j)) % packedBandModulus width

private theorem packedBandSum_congr {modulus a b c A B C : Int}
    (ha : a % modulus = A % modulus) (hb : b % modulus = B % modulus)
    (hc : c % modulus = C % modulus) : (a+b+c) % modulus = (A+B+C) % modulus := by
  rw [Int.add_emod (a+b) c,Int.add_emod (A+B) C,Int.add_emod a b,Int.add_emod A B,ha,hb,hc]

private theorem packedBandSum_emod (modulus a b c : Int) :
    (a % modulus+b % modulus+c % modulus) % modulus = (a+b+c) % modulus :=
  packedBandSum_congr (Int.emod_emod _ _) (Int.emod_emod _ _) (Int.emod_emod _ _)

private theorem read_mulPackedBand (width : Nat) (a b : PackedBandMatrix) (A B : Matrix (Nat → Int))
    (ha : ∀ i j, readPackedBand a i j = packCoefficients packedBandRadix width (A i j) % packedBandModulus width)
    (hb : ∀ i j, readPackedBand b i j = packCoefficients packedBandRadix width (B i j) % packedBandModulus width)
    (i j : Fin 3) :
    readPackedBand (mulPackedBand width a b) i j = packCoefficients packedBandRadix width (fun k =>
      upperConvolution (A i 0) (B 0 j) k+
      upperConvolution (A i 1) (B 1 j) k+
      upperConvolution (A i 2) (B 2 j) k) % packedBandModulus width := by
  simp only [readPackedBand,mulPackedBand,Vector.getElem_ofFn,packedBandProduct_eq]
  change (readPackedBand a i 0*readPackedBand b 0 j+
    readPackedBand a i 1*readPackedBand b 1 j+readPackedBand a i 2*readPackedBand b 2 j) % _ = _
  rw [packCoefficients_add,packCoefficients_add]
  simp only [ha,hb]
  apply packedBandSum_congr
  all_goals
    rw [← Int.mul_emod]
    exact (packCoefficients_convolution_emod _ _ _ _).symm

private def packedBandCoefficients (closing upper : Bool) (r s : KernelRun) : Matrix (Nat → Int) :=
  if closing then (if upper then closingBand r s else lowerClosingBand r s)
  else if upper then ordinaryBand r s else lowerOrdinaryBand r s

-- The destination's copy count does not appear in the bridge weights.
private theorem packedBandCoefficients_target_copies (closing upper : Bool) (r s : KernelRun) :
    packedBandCoefficients closing upper r {s with copies := 2} = packedBandCoefficients closing upper r s := by
  cases closing <;> cases upper <;> rfl

-- Six packed coefficients per entry of each bridge matrix.
private def packedBandTable (closing upper source : Bool) : Array PackedBandMatrix :=
  match closing,upper,source with
  | false,false,false => #[
    #v[#v[-31,32800,31744],#v[-30752,1047552,984064],#v[31744,-1049600,-31744]],
    #v[#v[-31,32800,31744],#v[-31490048,-1048576,-66060288],#v[0,0,0]],
    #v[#v[-31,32800,31744],#v[-33554432,0,0],#v[0,0,0]],
    #v[#v[-31,32800,31744],#v[0,0,0],#v[0,0,0]],
    #v[#v[-31,1025,31],#v[-30752,32736,961],#v[31744,-32800,-31]],
    #v[#v[-31,1025,31],#v[-31490048,33521664,984064],#v[0,-33554432,-32505856]],
    #v[#v[-31,1025,31],#v[-33554432,-33554432,-66060288],#v[0,0,0]],
    #v[#v[-31,1025,31],#v[0,0,0],#v[0,0,0]],
    #v[#v[-31,32800,31744],#v[-961,32736,30752],#v[31,-1025,-31]],
    #v[#v[-32505856,33554432,0],#v[-984064,33521664,31490048],#v[31,-1025,-31]],
    #v[#v[0,0,0],#v[66060288,-33554432,33554432],#v[31,-1025,-31]],
    #v[#v[0,0,0],#v[0,0,0],#v[31,-1025,-31]],
    #v[#v[-31744,1049600,31744],#v[-984064,1047552,30752],#v[31744,-32800,-31]],
    #v[#v[0,0,0],#v[66060288,-1048576,31490048],#v[31744,-32800,-31]],
    #v[#v[0,0,0],#v[0,0,33554432],#v[31744,-32800,-31]],
    #v[#v[0,0,0],#v[0,0,0],#v[31744,-32800,-31]]]
  | false,false,true => #[
    #v[#v[31,-1025,-31744],#v[961,-32736,-31490048],#v[-31744,33587200,0]],
    #v[#v[31,-1025,-31744],#v[984064,-33521664,-33554432],#v[0,0,0]],
    #v[#v[31,-1025,-31744],#v[-66060288,33554432,0],#v[0,0,0]],
    #v[#v[31,-1025,-31744],#v[0,0,0],#v[0,0,0]],
    #v[#v[32505856,-32800,-31],#v[-66060288,-1047552,-30752],#v[0,1048576,32505856]],
    #v[#v[32505856,-32800,-31],#v[0,1048576,-31490048],#v[0,0,0]],
    #v[#v[32505856,-32800,-31],#v[0,0,-33554432],#v[0,0,0]],
    #v[#v[32505856,-32800,-31],#v[0,0,0],#v[0,0,0]],
    #v[#v[32505856,-1048576,0],#v[30752,-1047552,66060288],#v[-31,32800,32505856]],
    #v[#v[0,0,0],#v[31490048,1048576,0],#v[-31,32800,32505856]],
    #v[#v[0,0,0],#v[33554432,0,0],#v[-31,32800,32505856]],
    #v[#v[0,0,0],#v[0,0,0],#v[-31,32800,32505856]],
    #v[#v[0,-33587200,-31744],#v[31490048,-32736,-961],#v[-31744,1025,31]],
    #v[#v[0,0,0],#v[33554432,-33521664,-984064],#v[-31744,1025,31]],
    #v[#v[0,0,0],#v[0,33554432,66060288],#v[-31744,1025,31]],
    #v[#v[0,0,0],#v[0,0,0],#v[-31744,1025,31]]]
  | false,true,false => #[
    #v[#v[0,33587200,-31744],#v[-31490048,-32736,961],#v[-31744,-1025,31]],
    #v[#v[0,0,0],#v[-33554432,-33521664,984064],#v[-31744,-1025,31]],
    #v[#v[0,0,0],#v[0,33554432,-66060288],#v[-31744,-1025,31]],
    #v[#v[0,0,0],#v[0,0,0],#v[-31744,-1025,31]],
    #v[#v[32505856,1048576,0],#v[-30752,-1047552,-66060288],#v[-31,-32800,32505856]],
    #v[#v[0,0,0],#v[-31490048,1048576,0],#v[-31,-32800,32505856]],
    #v[#v[0,0,0],#v[-33554432,0,0],#v[-31,-32800,32505856]],
    #v[#v[0,0,0],#v[0,0,0],#v[-31,-32800,32505856]],
    #v[#v[32505856,32800,-31],#v[66060288,-1047552,30752],#v[0,-1048576,32505856]],
    #v[#v[32505856,32800,-31],#v[0,1048576,31490048],#v[0,0,0]],
    #v[#v[32505856,32800,-31],#v[0,0,33554432],#v[0,0,0]],
    #v[#v[32505856,32800,-31],#v[0,0,0],#v[0,0,0]],
    #v[#v[31,1025,-31744],#v[-961,-32736,31490048],#v[-31744,-33587200,0]],
    #v[#v[31,1025,-31744],#v[-984064,-33521664,33554432],#v[0,0,0]],
    #v[#v[31,1025,-31744],#v[66060288,33554432,0],#v[0,0,0]],
    #v[#v[31,1025,-31744],#v[0,0,0],#v[0,0,0]]]
  | false,true,true => #[
    #v[#v[-31744,-1049600,31744],#v[984064,1047552,-30752],#v[31744,32800,-31]],
    #v[#v[0,0,0],#v[-66060288,-1048576,-31490048],#v[31744,32800,-31]],
    #v[#v[0,0,0],#v[0,0,-33554432],#v[31744,32800,-31]],
    #v[#v[0,0,0],#v[0,0,0],#v[31744,32800,-31]],
    #v[#v[-31,-32800,31744],#v[961,32736,-30752],#v[31,1025,-31]],
    #v[#v[-32505856,-33554432,0],#v[984064,33521664,-31490048],#v[31,1025,-31]],
    #v[#v[0,0,0],#v[-66060288,-33554432,-33554432],#v[31,1025,-31]],
    #v[#v[0,0,0],#v[0,0,0],#v[31,1025,-31]],
    #v[#v[-31,-1025,31],#v[30752,32736,-961],#v[31744,32800,-31]],
    #v[#v[-31,-1025,31],#v[31490048,33521664,-984064],#v[0,33554432,-32505856]],
    #v[#v[-31,-1025,31],#v[33554432,-33554432,66060288],#v[0,0,0]],
    #v[#v[-31,-1025,31],#v[0,0,0],#v[0,0,0]],
    #v[#v[-31,-32800,31744],#v[30752,1047552,-984064],#v[31744,1049600,-31744]],
    #v[#v[-31,-32800,31744],#v[31490048,-1048576,66060288],#v[0,0,0]],
    #v[#v[-31,-32800,31744],#v[33554432,0,0],#v[0,0,0]],
    #v[#v[-31,-32800,31744],#v[0,0,0],#v[0,0,0]]]
  | true,false,false => #[
    #v[#v[-992,1049600,-33554432],#v[-961,32736,31490048],#v[992,-32800,-1015808]],
    #v[#v[-992,1049600,-33554432],#v[-984064,33521664,33554432],#v[-33554432,-33554432,0]],
    #v[#v[-992,1049600,-33554432],#v[66060288,-33554432,0],#v[0,0,0]],
    #v[#v[-992,1049600,-33554432],#v[0,0,0],#v[0,0,0]],
    #v[#v[-32505856,1049600,31744],#v[-31490048,32736,961],#v[32505856,-32800,-31]],
    #v[#v[-32505856,1049600,31744],#v[-33554432,33521664,984064],#v[0,-33554432,-32505856]],
    #v[#v[-32505856,1049600,31744],#v[0,-33554432,-66060288],#v[0,0,0]],
    #v[#v[-32505856,1049600,31744],#v[0,0,0],#v[0,0,0]],
    #v[#v[-31744,33587200,0],#v[-961,32736,31490048],#v[31,-1025,-31744]],
    #v[#v[0,0,0],#v[-984064,33521664,33554432],#v[31,-1025,-31744]],
    #v[#v[0,0,0],#v[66060288,-33554432,0],#v[31,-1025,-31744]],
    #v[#v[0,0,0],#v[0,0,0],#v[31,-1025,-31744]],
    #v[#v[0,1048576,32505856],#v[66060288,1047552,30752],#v[32505856,-32800,-31]],
    #v[#v[0,0,0],#v[0,-1048576,31490048],#v[32505856,-32800,-31]],
    #v[#v[0,0,0],#v[0,0,33554432],#v[32505856,-32800,-31]],
    #v[#v[0,0,0],#v[0,0,0],#v[32505856,-32800,-31]]]
  | true,false,true => #[
    #v[#v[-31775,34636800,-33554432],#v[-1014816,983040,33554432],#v[33521664,-34603008,0]],
    #v[#v[-31775,34636800,-33554432],#v[34570240,-67108864,0],#v[0,0,0]],
    #v[#v[-31775,34636800,-33554432],#v[-33554432,0,0],#v[0,0,0]],
    #v[#v[-31775,34636800,-33554432],#v[0,0,0],#v[0,0,0]],
    #v[#v[-1016800,33825,1023],#v[-32474112,1049536,31713],#v[-1048576,-34636800,-1016800]],
    #v[#v[-1016800,33825,1023],#v[32505856,983040,32474112],#v[0,0,33554432]],
    #v[#v[-1016800,33825,1023],#v[0,-67108864,-32505856],#v[0,0,0]],
    #v[#v[-1016800,33825,1023],#v[0,0,0],#v[0,0,0]],
    #v[#v[32538624,33554432,0],#v[-1014816,983040,33554432],#v[1023,-1082400,32538624]],
    #v[#v[0,0,0],#v[34570240,-67108864,0],#v[1023,-1082400,32538624]],
    #v[#v[0,0,0],#v[-33554432,0,0],#v[1023,-1082400,32538624]],
    #v[#v[0,0,0],#v[0,0,0],#v[1023,-1082400,32538624]],
    #v[#v[0,33554432,-33554432],#v[32505856,983040,32474112],#v[33521664,-1082400,-31775]],
    #v[#v[0,0,0],#v[0,-67108864,-32505856],#v[33521664,-1082400,-31775]],
    #v[#v[0,0,0],#v[0,0,0],#v[33521664,-1082400,-31775]],
    #v[#v[0,0,0],#v[0,0,0],#v[33521664,-1082400,-31775]]]
  | true,true,false => #[
    #v[#v[31744,32800,-31],#v[-30752,-32736,961],#v[-31,-1025,31]],
    #v[#v[0,33554432,-32505856],#v[-31490048,-33521664,984064],#v[-31,-1025,31]],
    #v[#v[0,0,0],#v[-33554432,33554432,-66060288],#v[-31,-1025,31]],
    #v[#v[0,0,0],#v[0,0,0],#v[-31,-1025,31]],
    #v[#v[31744,1049600,-31744],#v[-30752,-1047552,984064],#v[-31,-32800,31744]],
    #v[#v[0,0,0],#v[-31490048,1048576,-66060288],#v[-31,-32800,31744]],
    #v[#v[0,0,0],#v[-33554432,0,0],#v[-31,-32800,31744]],
    #v[#v[0,0,0],#v[0,0,0],#v[-31,-32800,31744]],
    #v[#v[31744,32800,-31],#v[66060288,1048576,31490048],#v[0,0,0]],
    #v[#v[31744,32800,-31],#v[0,0,33554432],#v[0,0,0]],
    #v[#v[31744,32800,-31],#v[0,0,0],#v[0,0,0]],
    #v[#v[31744,32800,-31],#v[0,0,0],#v[0,0,0]],
    #v[#v[31,1025,-31],#v[-984064,-33521664,31490048],#v[-32505856,-33554432,0]],
    #v[#v[31,1025,-31],#v[66060288,33554432,33554432],#v[0,0,0]],
    #v[#v[31,1025,-31],#v[0,0,0],#v[0,0,0]],
    #v[#v[31,1025,-31],#v[0,0,0],#v[0,0,0]]]
  | true,true,true => #[
    #v[#v[32537600,1082400,-1023],#v[-32474112,-2064352,31713],#v[-1047552,-1082400,31775]],
    #v[#v[0,33554432,1048576],#v[32505856,33587200,32474112],#v[-1047552,-1082400,31775]],
    #v[#v[0,0,0],#v[0,33554432,-32505856],#v[-1047552,-1082400,31775]],
    #v[#v[0,0,0],#v[0,0,0],#v[-1047552,-1082400,31775]],
    #v[#v[31775,33825,-1023],#v[-31713,-64511,31713],#v[-1023,-33825,31775]],
    #v[#v[32505856,34603008,1048576],#v[-32474112,-66059264,32474112],#v[-1023,-33825,31775]],
    #v[#v[0,0,0],#v[32505856,1048576,-32505856],#v[-1023,-33825,31775]],
    #v[#v[0,0,0],#v[0,0,0],#v[-1023,-33825,31775]],
    #v[#v[32537600,1082400,-1023],#v[34570240,-66059264,1014816],#v[1048576,-34635776,32537600]],
    #v[#v[32537600,1082400,-1023],#v[-33554432,1048576,-34570240],#v[0,0,0]],
    #v[#v[32537600,1082400,-1023],#v[0,0,33554432],#v[0,0,0]],
    #v[#v[32537600,1082400,-1023],#v[0,0,0],#v[0,0,0]],
    #v[#v[31775,33825,-1023],#v[-1014816,-2064352,1014816],#v[-1047552,-34636800,32537600]],
    #v[#v[31775,33825,-1023],#v[34570240,33587200,-34570240],#v[0,0,0]],
    #v[#v[31775,33825,-1023],#v[-33554432,33554432,33554432],#v[0,0,0]],
    #v[#v[31775,33825,-1023],#v[0,0,0],#v[0,0,0]]]

private def lookupPackedBand (closing upper source : Bool) (sourceSign targetSign : Sign)
    (size : Fin 4) : PackedBandMatrix :=
  let index := (if sourceSign = .negative then 8 else 0)+
    (if targetSign = .negative then 4 else 0)+size.val
  (packedBandTable closing upper source)[index]?.getD #v[#v[0,0,0],#v[0,0,0],#v[0,0,0]]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem lookupPackedBand_eq (closing upper source : Bool) (sourceSign targetSign : Sign)
    (size : Fin 4) :
    lookupPackedBand closing upper source sourceSign targetSign size =
      rawPackedBand 6 (packedBandCoefficients closing upper ⟨source,sourceSign,2*(size.val+1)⟩
        ⟨if closing then false else !source,targetSign,2⟩) := by
  cases closing <;> cases upper <;> cases source <;> cases sourceSign <;> cases targetSign <;>
    revert size <;> decide +kernel

private def cachedPackedBand (width : Nat) (closing upper : Bool) (r s : KernelRun) : PackedBandMatrix :=
  if width ≤ 6 ∧ s.second = (if closing then false else !r.second) then
    match r.copies with
    | 2 => reducePackedBand width (lookupPackedBand closing upper r.second r.sign s.sign 0)
    | 4 => reducePackedBand width (lookupPackedBand closing upper r.second r.sign s.sign 1)
    | 6 => reducePackedBand width (lookupPackedBand closing upper r.second r.sign s.sign 2)
    | 8 => reducePackedBand width (lookupPackedBand closing upper r.second r.sign s.sign 3)
    | _ => storePackedBand width (packedBandCoefficients closing upper r s)
  else storePackedBand width (packedBandCoefficients closing upper r s)

private theorem cachedPackedBand_eq (width : Nat) (closing upper : Bool) (r s : KernelRun) :
    cachedPackedBand width closing upper r s = storePackedBand width (packedBandCoefficients closing upper r s) := by
  by_cases useTable : width ≤ 6 ∧ s.second = (if closing then false else !r.second)
  · simp only [cachedPackedBand,ite_eq_left useTable]
    split
    all_goals first |
      (rw [lookupPackedBand_eq, reducePackedBand_raw _ _ useTable.1, ← packedBandCoefficients_target_copies closing upper r s]
       cases r; cases s
       simp_all <;> rfl) | rfl
  · rw [cachedPackedBand,ite_eq_right useTable]

private def storedPackedTraceBand (width : Nat) (upper : Bool) (first r : KernelRun) :
    List KernelRun → PackedBandMatrix
  | [] => cachedPackedBand width true upper r first
  | next::rest =>
    mulPackedBand width (cachedPackedBand width false upper r next) (storedPackedTraceBand width upper first next rest)

private theorem storedPackedTraceBand_eq (width : Nat) (upper : Bool) (first r : KernelRun) (rest : List KernelRun) :
    ∀ i j, readPackedBand (storedPackedTraceBand width upper first r rest) i j =
      packCoefficients packedBandRadix width
        (readBand (if upper then storedForwardBand width first r rest else storedLowerBand width first r rest) i j) %
        packedBandModulus width := by
  cases upper <;> induction rest generalizing r with
  | nil =>
    intro i j
    simp only [storedPackedTraceBand,cachedPackedBand_eq,packedBandCoefficients,storedForwardBand,
      storedLowerBand,ite_false,ite_true,Bool.false_eq_true,read_storePackedBand]
    congr 1
    apply packCoefficients_congr
    intro k inside
    exact (read_storeBand width _ i j k inside).symm
  | cons s rest ih =>
    intro i j
    simp only [storedPackedTraceBand,cachedPackedBand_eq,packedBandCoefficients,storedForwardBand,
      storedLowerBand,ite_false,ite_true,Bool.false_eq_true]
    rw [read_mulPackedBand _ _ _ _ _ (read_storePackedBand _ _) (ih s)]
    congr 1
    apply packCoefficients_congr
    intro k inside
    rw [read_storeBand _ _ _ _ _ inside]
    have addCongr {a b c d : Int} (h : a = b) (h' : c = d) : a+c = b+d := by rw [h,h']
    apply addCongr <;> try apply addCongr
    all_goals
      apply upperConvolution_congr_below
      · intro l le
        exact (read_storeBand _ _ _ _ _ (by omega)).symm
      · intro l le
        rfl

-- Storing a single supported row avoids reopening a tail matrix for
-- terms whose other rows are zero.
private inductive SparsePackedBand
  | full (matrix : PackedBandMatrix)
  | row (index : Fin 3) (entries : Vector Int 3)

private def expandPackedBand : SparsePackedBand → PackedBandMatrix
  | .full matrix => matrix
  | .row index entries => Vector.ofFn fun i => if i = index then entries else Vector.replicate 3 0

private def compactPackedBand (width : Nat) (upper : Bool) (r : KernelRun)
    (matrix : PackedBandMatrix) : SparsePackedBand :=
  let index := preferredIndex (if upper then r.sign else r.sign.flip)
  if width+2 ≤ r.copies && (List.finRange 3).all (fun i =>
      i == index || (List.finRange 3).all (fun j => readPackedBand matrix i j == 0)) then
    .row index matrix[index.val]
  else .full matrix

private theorem expand_compactPackedBand (width : Nat) (upper : Bool) (r : KernelRun)
    (matrix : PackedBandMatrix) : expandPackedBand (compactPackedBand width upper r matrix) = matrix := by
  let index := preferredIndex (if upper then r.sign else r.sign.flip)
  let accept := decide (width+2 ≤ r.copies) && (List.finRange 3).all (fun i =>
    i == index || (List.finRange 3).all (fun j => readPackedBand matrix i j == 0))
  change expandPackedBand (if accept = true then .row index matrix[index.val] else .full matrix) = matrix
  by_cases h : accept = true
  · rw [ite_eq_left h]
    have rows := (Bool.and_eq_true_iff.mp h).2
    apply Vector.ext
    intro i hi
    have row := List.all_eq_true.mp rows ⟨i,hi⟩ (List.mem_finRange _)
    by_cases same : (⟨i,hi⟩ : Fin 3) = index
    · have equalIndex : index.val = i := congrArg Fin.val same.symm
      simp [expandPackedBand,same,equalIndex]
    · have zeros := (Bool.or_eq_true_iff.mp row).resolve_left (fun eq => same (beq_iff_eq.mp eq))
      have allZero (j : Fin 3) : readPackedBand matrix ⟨i,hi⟩ j = 0 :=
        beq_iff_eq.mp (List.all_eq_true.mp zeros j (List.mem_finRange j))
      apply Vector.ext
      intro j hj
      simpa [expandPackedBand,same,readPackedBand] using (allZero ⟨j,hj⟩).symm
  · rw [ite_eq_right h]
    rfl

private def packedRowMul (width : Nat) (a : Vector Int 3) (b : SparsePackedBand) : Vector Int 3 :=
  match b with
  | .full matrix => Vector.ofFn fun j : Fin 3 =>
    (packedBandProduct a[0] matrix[0][j.val]+
     packedBandProduct a[1] matrix[1][j.val]+
     packedBandProduct a[2] matrix[2][j.val]) % packedBandModulus width
  | .row i entries => Vector.ofFn fun j : Fin 3 =>
    packedBandProduct a[i.val] entries[j.val] % packedBandModulus width

private theorem packedRowMul_entry (width : Nat) (a : Vector Int 3) (b : SparsePackedBand) (j : Fin 3) :
    (packedRowMul width a b)[j.val] =
      (packedBandProduct a[0] (expandPackedBand b)[0][j.val]+
       packedBandProduct a[1] (expandPackedBand b)[1][j.val]+
       packedBandProduct a[2] (expandPackedBand b)[2][j.val]) % packedBandModulus width := by
  cases b with
  | full matrix => simp [packedRowMul,expandPackedBand]
  | row i entries =>
    rcases fin_three i with rfl | rfl | rfl <;>
      simp [packedRowMul,expandPackedBand,packedBandProduct_eq]

private def sparsePackedBandMul (width : Nat) (a b : SparsePackedBand) : SparsePackedBand :=
  match a with
  | .full matrix => .full (Vector.ofFn fun i : Fin 3 => packedRowMul width matrix[i.val] b)
  | .row i entries => .row i (packedRowMul width entries b)

private theorem expand_sparsePackedBandMul (width : Nat) (a b : SparsePackedBand) :
    expandPackedBand (sparsePackedBandMul width a b) =
      mulPackedBand width (expandPackedBand a) (expandPackedBand b) := by
  cases a with
  | full matrix =>
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simpa [sparsePackedBandMul,expandPackedBand,mulPackedBand,readPackedBand] using
      packedRowMul_entry width matrix[i] b ⟨j,hj⟩
  | row index entries =>
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    by_cases same : (⟨i,hi⟩ : Fin 3) = index
    · simpa [sparsePackedBandMul,expandPackedBand,mulPackedBand,readPackedBand,same] using
        packedRowMul_entry width entries b ⟨j,hj⟩
    · simp [sparsePackedBandMul,expandPackedBand,mulPackedBand,readPackedBand,same,packedBandProduct_eq]

private def storedSparseTraceBand (width : Nat) (upper : Bool) (first r : KernelRun) :
    List KernelRun → SparsePackedBand
  | [] => compactPackedBand width upper r (cachedPackedBand width true upper r first)
  | s::rest => sparsePackedBandMul width
    (compactPackedBand width upper r (cachedPackedBand width false upper r s))
    (storedSparseTraceBand width upper first s rest)

private theorem expand_storedSparseTraceBand (width : Nat) (upper : Bool) (first r : KernelRun)
    (rest : List KernelRun) :
    expandPackedBand (storedSparseTraceBand width upper first r rest) =
      storedPackedTraceBand width upper first r rest := by
  induction rest generalizing r with
  | nil => simp only [storedSparseTraceBand,storedPackedTraceBand,expand_compactPackedBand]
  | cons s rest ih =>
    simp only [storedSparseTraceBand,storedPackedTraceBand,expand_sparsePackedBandMul,expand_compactPackedBand,ih]

/-- Pack the leading trace-band coefficients modulo `32^width`. -/
def forwardRunTracePackedBandAt (width : Nat) (upper : Bool) (first : KernelRun) (rest : List KernelRun) : Int :=
  let m := expandPackedBand (storedSparseTraceBand width upper first first rest)
  (readPackedBand m 0 0+readPackedBand m 1 1+readPackedBand m 2 2) % packedBandModulus width

/-- A nonzero packed band certifies that at least one of its coefficients is nonzero. -/
theorem forwardRunTracePackedBandAt_eq_zero (width : Nat) (upper : Bool) (first : KernelRun) (rest : List KernelRun)
    (vanish : ∀ k : Fin width,
      (if upper then forwardRunTraceBandCoefficients first rest width else
        forwardRunTraceLowerCoefficients first rest width)[k.val] = 0) :
    forwardRunTracePackedBandAt width upper first rest = 0 := by
  let m := if upper then storedForwardBand width first first rest else storedLowerBand width first first rest
  have zero (k : Nat) (inside : k < width) :
      readBand m 0 0 k+readBand m 1 1 k+readBand m 2 2 k = 0 := by
    cases upper <;>
      simpa only [m,forwardRunTraceBandCoefficients,forwardRunTraceLowerCoefficients,
        Bool.false_eq_true,ite_false,ite_true,Vector.getElem_ofFn] using vanish ⟨k,inside⟩
  have packZero : packCoefficients packedBandRadix width (fun k =>
      readBand m 0 0 k+readBand m 1 1 k+readBand m 2 2 k) = 0 := by
    rw [packCoefficients_congr _ _ _ (fun _ => 0) zero]
    have allWidths (n : Nat) : packCoefficients packedBandRadix n (fun _ => 0) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [packCoefficients,ih]
    exact allWidths width
  rw [packCoefficients_add,packCoefficients_add] at packZero
  unfold forwardRunTracePackedBandAt
  simp only [expand_storedSparseTraceBand,storedPackedTraceBand_eq,packedBandSum_emod]
  change ((packCoefficients packedBandRadix width (readBand m 0 0)+
    packCoefficients packedBandRadix width (readBand m 1 1))+
    packCoefficients packedBandRadix width (readBand m 2 2)) % packedBandModulus width = 0
  rw [packZero]
  rfl

/-- The first four trace-band coefficients packed modulo `32^4`. -/
def forwardRunTracePackedBand (upper : Bool) (first : KernelRun) (rest : List KernelRun) : Int :=
  forwardRunTracePackedBandAt 4 upper first rest

theorem forwardRunTracePackedBand_eq_zero (upper : Bool) (first : KernelRun) (rest : List KernelRun)
    (vanish : ∀ k : Fin 4,
      (if upper then forwardRunTraceBandCoefficients first rest 4 else forwardRunTraceLowerCoefficients first rest 4)[k.val] = 0) :
    forwardRunTracePackedBand upper first rest = 0 :=
  forwardRunTracePackedBandAt_eq_zero 4 upper first rest vanish

end Jones.TL₄.FoldKernelTransfer
