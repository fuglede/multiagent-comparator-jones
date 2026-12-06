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
  (rightCopies r:Int)+4+(leftCopies s:Int)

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
  referenceBridgeCoefficient true false i j (cappedBridgeDegree r s 4 i j)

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

private theorem forward_closing_top (r s : KernelRun) (hLast : r.second = true) (hFirst : s.second = false)
    (enough : 2 ≤ r.copies) (i j : Fin 3) :
    DegreeLE (closing (fifthPowerReferenceSeed .positive) r s i j) (closingTopDegree r s) ∧
      laurentCoefficient (closing (fifthPowerReferenceSeed .positive) r s i j) (closingTopDegree r s) =
        closingTopMatrix r s i j := by
  have upper := forwardClosing_twoCopy_upper r.sign s.sign i j
  have weights := weight_mono r s enough 4 i j
  have bounded : DegreeLE (referenceBridge true false i j) (closingTopDegree r s-outgoingWeight r i-incomingWeight s j) := by
    apply upper.mono
    simpa [leftCopies,closingTopDegree,hLast,hFirst] using weights
  have result := weighted_coefficient_at_bound (referenceBridge true false) (outgoingWeight r) (incomingWeight s)
    (closingTopDegree r s) i j bounded
  have coefficient := cap_bridge_coefficient (referenceBridge true false i j) r s enough 4 i j
    (by simpa [leftCopies,hLast,hFirst] using upper)
  rw [← hLast,← hFirst,← runReferenceBridge] at result coefficient
  rw [closingTopMatrix,referenceBridgeCoefficient_eq,← hLast,← hFirst,← runReferenceBridge]
  exact ⟨by simpa [closing,enter,exit,diagonalPower,incomingWeight,outgoingWeight,mul_assoc] using result.1,
    by simpa [closing,enter,exit,diagonalPower,incomingWeight,outgoingWeight,mul_assoc,closingTopDegree]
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
  exact congrArg (referenceBridgeCoefficient true false i j) (capBridgeDegree_cap r s 4 i j)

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
    (alt : Alternating r rest) (hFirst : first.second = false) (hLast : (finalRun r rest).second = true)
    (enough : ∀ s ∈ r::rest, 2 ≤ s.copies) :
    let degree := forwardTopDegree first r rest
    let cycle := cycleProduct (fifthPowerReferenceSeed .positive) first r rest
    (rightCopies r:Int)+copiesSum rest+(leftCopies first:Int)+4 ≤ degree ∧
      (∀ i j, DegreeLE (cycle i j) degree ∧ laurentCoefficient (cycle i j) degree = forwardTopMatrix first r rest i j) := by
  induction alt with
  | @last r =>
    refine ⟨?_,?_⟩
    · simp [copiesSum,forwardTopDegree,closingTopDegree]
      omega
    · exact forward_closing_top r first hLast hFirst (enough r (by simp))
  | @next r s rest diff _ ih =>
    obtain ⟨below,tail⟩ := ih hLast (fun a mem => enough a (List.mem_cons_of_mem _ mem))
    have edge := ordinary_top r s diff (enough r (by simp))
    have halves := split_copies s (enough s (by simp))
    have nonneg := ordinaryBridgeDegree_nonneg r.second r.sign s.sign
    simp only [forwardTopDegree,cycleProduct,forwardTopMatrix,copiesSum]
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
  obtain ⟨below,top⟩ := forward_cycle_top first first rest alt hFirst hLast enough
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

end Jones.TL₄.FoldKernelTransfer
