import Proofs.FourStrandFoldKernelTransfer

/-!
# Unbounded alternating folding-kernel factors

When every run has at least six copies, splitting its power between
the two adjacent bridges isolates one leading coefficient in each
bridge. The product has a nonzero leading trace coefficient above
that of the target trace, independently of the number of runs.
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

def kernelRunsSeed (runs : List KernelRun) : BraidWord 3 :=
  kernelRunsWord runs ++ fifthPowerReferenceSeed .positive

private def preferred (s : Sign) : Fin 3 :=
  if s = .positive then 2 else 0

private theorem preferred_outside (s : Sign) : OutsideIndex (preferred s) := by cases s <;> simp [OutsideIndex,preferred]

private theorem preferred_direction (s : Sign) : direction s (preferred s) = 1 := by cases s <;> decide

private theorem other_direction (s : Sign) (i : Fin 3) (hne : i ≠ preferred s) : direction s i ≤ 0 := by
  cases s <;> rcases fin_three i with rfl | rfl | rfl <;> first | exact False.elim (hne rfl) | decide

private def leftCopies (r : KernelRun) : Nat := r.copies/2

private def rightCopies (r : KernelRun) : Nat := r.copies-leftCopies r

private theorem halves_sum (r : KernelRun) : leftCopies r+rightCopies r = r.copies := by
  dsimp [leftCopies,rightCopies]
  omega

private theorem left_large (r : KernelRun) (large : 6 ≤ r.copies) : 3 ≤ leftCopies r := by
  dsimp [leftCopies]
  omega

private theorem right_large (r : KernelRun) (large : 6 ≤ r.copies) : 3 ≤ rightCopies r := by
  dsimp [leftCopies,rightCopies]
  omega

private def enter (r : KernelRun) : Matrix Laurent := mul (runBasis r.second) (diagonalPower r.sign (leftCopies r))

private def exit (r : KernelRun) : Matrix Laurent := mul (diagonalPower r.sign (rightCopies r)) (runDualBasis r.second)

private def transfer (r s : KernelRun) : Matrix Laurent := mul (exit r) (enter s)

private def closing (r first : KernelRun) : Matrix Laurent :=
  mul (exit r) (mul (wordMatrix (fifthPowerReferenceSeed .positive)) (enter first))

private def cycleProduct (first : KernelRun) (current : KernelRun) : List KernelRun → Matrix Laurent
  | [] => closing current first
  | next::rest => mul (transfer current next) (cycleProduct first next rest)

private theorem selected_weight (s : Sign) (n : Nat) : direction s (preferred s)*(n:Int) = n := by
  simp [preferred_direction,Int.one_mul]

private theorem weight_nonpreferred (s : Sign) (i : Fin 3) (n : Nat) (hne : i ≠ preferred s) :
    direction s i*(n:Int) ≤ 0 :=
  Int.mul_nonpos_of_nonpos_of_nonneg (other_direction s i hne) (by omega)

private theorem weight_max (s : Sign) (i : Fin 3) (n : Nat) :
    direction s i*(n:Int) ≤ direction s (preferred s)*(n:Int) := by
  by_cases same : i = preferred s
  · rw [same]
    exact Int.le_refl _
  · rw [selected_weight]
    have := weight_nonpreferred s i n same
    omega

private theorem weight_gap (s : Sign) (i : Fin 3) (n : Nat) (hne : i ≠ preferred s)
    (large : 3 ≤ n) (upper d : Int) (gap : upper ≤ d+2) :
    direction s i*(n:Int)+upper < direction s (preferred s)*(n:Int)+d := by
  rw [selected_weight]
  have := weight_nonpreferred s i n hne
  omega

private theorem transfer_corner (r s : KernelRun) (different : r.second ≠ s.second)
    (largeR : 6 ≤ r.copies) (largeS : 6 ≤ s.copies) :
    ∃ d : Int, 6 ≤ d ∧ Corner (transfer r s) d (preferred r.sign) (preferred s.sign) := by
  let sg : Sign := if r.second then .negative else .positive
  obtain ⟨upper,d,nonneg,range,bounds,cornerBound,nonzero⟩ :=
    bridge_bounds sg (preferred_outside r.sign) (preferred_outside s.sign)
  have weighted := corner_of_diagonal_weights (bridge sg)
    (fun i => direction r.sign i*(rightCopies r:Int)) (fun i => direction s.sign i*(leftCopies s:Int))
    (preferred r.sign) (preferred s.sign) upper d bounds cornerBound nonzero
    (fun i h => weight_gap r.sign i (rightCopies r) h (right_large r largeR) upper d range)
    (fun i h => weight_gap s.sign i (leftCopies s) h (left_large s largeS) upper d range)
    (fun i => weight_max r.sign i (rightCopies r)) (fun i => weight_max s.sign i (leftCopies s))
  have form : mul (mul (diagonalPower r.sign (rightCopies r)) (bridge sg))
      (diagonalPower s.sign (leftCopies s)) = transfer r s := by
    rw [show bridge sg = mul (runDualBasis r.second) (runBasis s.second) from (runBridge _ _ different).symm]
    simp [transfer,enter,exit,mul_assoc]
  change Corner (mul (mul (diagonalPower r.sign (rightCopies r)) (bridge sg))
    (diagonalPower s.sign (leftCopies s))) _ _ _ at weighted
  rw [form,selected_weight,selected_weight] at weighted
  refine ⟨(rightCopies r:Int)+d+(leftCopies s:Int),?_,weighted⟩
  have := right_large r largeR
  have := left_large s largeS
  omega

private theorem closing_corner (r first : KernelRun) (compatible : CompatibleEndpoints first r)
    (largeR : 6 ≤ r.copies) (largeFirst : 6 ≤ first.copies) :
    ∃ d : Int, 8 ≤ d ∧ Corner (closing r first) d (preferred r.sign) (preferred first.sign) := by
  have preferred_injective : Function.Injective preferred := by
    intro a b eq
    cases a <;> cases b <;> simp_all [preferred]
  have allowed (orient : r.second = false ∧ first.second = true) : preferred r.sign ≠ preferred first.sign :=
    fun eq => compatible orient (preferred_injective eq)
  obtain ⟨d,lower,gap,bounds,bound,nonzero⟩ := reference_bounds r.second first.second
    (preferred_outside r.sign) (preferred_outside first.sign) allowed
  have weighted := corner_of_diagonal_weights (referenceBridge r.second first.second)
    (fun i => direction r.sign i*(rightCopies r:Int)) (fun i => direction first.sign i*(leftCopies first:Int))
    (preferred r.sign) (preferred first.sign) 4 d bounds bound nonzero
    (fun i h => weight_gap r.sign i (rightCopies r) h (right_large r largeR) 4 d gap)
    (fun i h => weight_gap first.sign i (leftCopies first) h (left_large first largeFirst) 4 d gap)
    (fun i => weight_max r.sign i (rightCopies r)) (fun i => weight_max first.sign i (leftCopies first))
  have form : mul (mul (diagonalPower r.sign (rightCopies r)) (referenceBridge r.second first.second))
      (diagonalPower first.sign (leftCopies first)) = closing r first := by
    rw [← runReferenceBridge]
    simp [closing,exit,enter,mul_assoc]
  change Corner (mul (mul (diagonalPower r.sign (rightCopies r)) (referenceBridge r.second first.second))
    (diagonalPower first.sign (leftCopies first))) _ _ _ at weighted
  rw [form,selected_weight,selected_weight] at weighted
  refine ⟨(rightCopies r:Int)+d+(leftCopies first:Int),?_,weighted⟩
  have := right_large r largeR
  have := left_large first largeFirst
  omega

private theorem cycleProduct_corner (first r : KernelRun) (rest : List KernelRun)
    (alt : Alternating r rest) (compatible : CompatibleEndpoints first (finalRun r rest))
    (largeFirst : 6 ≤ first.copies) (large : ∀ s ∈ r::rest, 6 ≤ s.copies) :
    ∃ d : Int, 6*(rest.length:Int)+8 ≤ d ∧
      Corner (cycleProduct first r rest) d (preferred r.sign) (preferred first.sign) := by
  induction alt with
  | @last r =>
    have endpoint : CompatibleEndpoints first r := compatible
    simpa [cycleProduct] using closing_corner r first endpoint (large r (by simp)) largeFirst
  | @next r s rest diff _ ih =>
    obtain ⟨d,lower,loc⟩ := transfer_corner r s diff (large r (by simp)) (large s (by simp))
    obtain ⟨e,below,tail⟩ := ih compatible (fun a mem => large a (List.mem_cons_of_mem _ mem))
    refine ⟨d+e,?_,loc.mul tail⟩
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

private def runBlocks : List KernelRun → Matrix Laurent
  | [] => identity
  | r::rest => mul (mul (enter r) (exit r)) (runBlocks rest)

private theorem traceProduct_form (first r : KernelRun) (rest : List KernelRun) :
    cycleProduct first r rest = mul (exit r)
      (mul (runBlocks rest) (mul (wordMatrix (fifthPowerReferenceSeed .positive)) (enter first))) := by
  induction rest generalizing r with
  | nil => simp [cycleProduct,runBlocks,identity_mul,closing]
  | cons s rest ih => simp [cycleProduct,runBlocks,transfer,ih,mul_assoc]

private theorem traceProduct_trace (first : KernelRun) (rest : List KernelRun) :
    trace (cycleProduct first first rest) = trace (mul (runBlocks (first::rest)) (wordMatrix (fifthPowerReferenceSeed .positive))) := by
  rw [traceProduct_form]
  rw [← mul_assoc (runBlocks rest), ← mul_assoc (exit first)]
  rw [trace_mul_comm _ (enter first)]
  simp [runBlocks,mul_assoc]

private theorem runBlock_eval (r : KernelRun) :
    mul (enter r) (exit r) = scale basisFactor (wordMatrix r.word) := by
  calc
    _ = mul (mul (runBasis r.second) (mul (diagonalPower r.sign (leftCopies r))
        (diagonalPower r.sign (rightCopies r)))) (runDualBasis r.second) := by
      simp [enter,exit,mul_assoc]
    _ = mul (mul (wordMatrix r.word) (runBasis r.second)) (runDualBasis r.second) := by
      rw [diagonalPower_add,halves_sum,KernelRun.word,power_basis]
    _ = _ := by rw [mul_assoc,runBasis_cancel,scale_mul_right,mul_identity]

private theorem runBlocks_eq (runs : List KernelRun) :
    runBlocks runs = scale (basisFactor^runs.length) (wordMatrix (kernelRunsWord runs)) := by
  induction runs with
  | nil =>
    simp [runBlocks,kernelRunsWord,wordMatrix_nil,Semiring.pow_zero]
    funext i j
    exact (Semiring.one_mul _).symm
  | cons r rest ih =>
    rw [runBlocks,runBlock_eval,ih,scale_mul_left,scale_mul_right,kernelRunsWord,wordMatrix_append,
      List.length_cons,Semiring.pow_succ]
    funext i j
    simp only [scale]
    grind only

private theorem traceProduct_scaled (first : KernelRun) (rest : List KernelRun) :
    trace (cycleProduct first first rest) = basisFactor^(first::rest).length*trace (wordMatrix (kernelRunsSeed (first::rest))) := by
  rw [traceProduct_trace,runBlocks_eq,scale_mul_left,trace_scale,kernelRunsSeed,wordMatrix_append]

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

/-- No alternating product with compatible endpoints and at least six
copies in each run has the standard trace required of a unit-Jones
normalized fifth power. -/
theorem kernelRunsSeed_trace_ne (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ s ∈ first::rest, 6 ≤ s.copies) :
    coefficient (standardTracePolynomial (kernelRunsSeed (first::rest))) ≠ coefficient [(2,-1)] := by
  intro standard
  obtain ⟨d,lower,corner⟩ := cycleProduct_corner first first rest alt compatible (large _ (by simp)) large
  have targetBound : DegreeLE (-monomial 2) 2 := by
    apply DegreeLE.neg
    apply degreeLE_ofPolynomial
    decide
  have limit := ((basisFactor_bound.pow (first::rest).length).mul targetBound)
  have higher : ((first::rest).length:Int)*2+2 < d := by
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
    omega
  have leading := corner.trace.2
  rw [traceProduct_scaled,target_trace _ standard] at leading
  exact leading (limit d higher)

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

/-- The trace obstruction also excludes any Artin representative of such
an alternating factor from the positive unit-Jones normalized fifth powers. -/
theorem normalized_fifthPower_not_unitJones_of_long_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ s ∈ first::rest, 6 ≤ s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (kernelRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  let seed := kernelRunsSeed (first::rest)
  have cyclic : ArtinWord.Cyclic (ArtinWord.ofWord v) (ArtinWord.ofWord seed) := factor ▸ .refl _
  have move := signedFullTwist_power_markov_of_cyclic cyclic (-2) 5
  intro unit
  have seedUnit := (jonesCoefficient_markov move).symm.trans unit
  have trace := (normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor
    .positive seed (runs_generated (first::rest)) (ArtinWord.ofWord_append _ _)).mp seedUnit
  exact kernelRunsSeed_trace_ne first rest alt compatible large trace

/-- The same exclusion applies to the negative reference with the mirrored
kernel generators. -/
theorem normalized_fifthPower_not_unitJones_of_mirrored_long_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun)
    (alt : Alternating first rest) (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ s ∈ first::rest, 6 ≤ s.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (kernelRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  let source : Braid := ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩
  let target : Braid := ⟨3,addSignedFullTwists (-2) (List.replicate 5 (v.map Crossing.mirror)).flatten⟩
  have move : MarkovEquivalent source.mirror target := mirror_doubleFullTwist_power v 5
  intro unit
  have mirrorUnit : jonesCoefficient source.mirror = oneCoefficient := by
    funext j
    have reflection := ThreeStrand.jonesCoefficient_mirror source.word j
    change jonesCoefficient source.mirror j = jonesCoefficient source (-j) at reflection
    rw [reflection,congrFun unit (-j)]
    simp [oneCoefficient]
  exact normalized_fifthPower_not_unitJones_of_long_kernel_runs (v.map Crossing.mirror)
    first rest alt compatible large factor ((jonesCoefficient_markov move).symm.trans mirrorUnit)

end Jones.TL₄.FoldKernelTransfer
