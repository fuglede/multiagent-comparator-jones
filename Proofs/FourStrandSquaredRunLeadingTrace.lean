import Proofs.FourStrandFoldKernelRunMoments

/-!
# Leading trace coefficients of squared-generator runs

A square contributes two copies of its kernel generator. The computed
boundary coefficients therefore depend on the sign and on whether the
run has one or more than one square.
-/

namespace Jones.TL₄.FoldKernelTransfer

open SparseLaurent

private def doubled (r : KernelRun) : KernelRun := {r with copies := 2*r.copies}

private theorem doubled_alternating {r : KernelRun} {rest : List KernelRun} (alt : Alternating r rest) :
    Alternating (doubled r) (rest.map doubled) := by
  induction alt with
  | last => exact .last
  | next differs _ tail => exact .next differs tail

private theorem doubled_finalRun (first : KernelRun) (rest : List KernelRun) :
    finalRun (doubled first) (rest.map doubled) = doubled (finalRun first rest) := by
  induction rest generalizing first with
  | nil => rfl
  | cons r rest ih => exact ih r

/-- The computed boundary coefficient for alternating runs of squares. -/
def squaredForwardRunTopCoefficient (first : KernelRun) (rest : List KernelRun) : Int :=
  forwardRunTraceTopCoefficient (doubled first) (rest.map doubled)

/-- Each squared run of two or more squares can be replaced by two
squares when computing the selected coefficient. -/
theorem squaredForwardRunTopCoefficient_cap (first : KernelRun) (rest : List KernelRun) :
    let cap := fun r : KernelRun => {r with copies := min r.copies 2}
    squaredForwardRunTopCoefficient (cap first) (rest.map cap) = squaredForwardRunTopCoefficient first rest := by
  let cap := fun r : KernelRun => {r with copies := min r.copies 2}
  have cap_eq (r : KernelRun) : (doubled (cap r)).capAtThree = (doubled r).capAtThree := by
    show {r with copies := min (2*min r.copies 2) 3} = {r with copies := min (2*r.copies) 3}
    congr 1
    omega
  change forwardRunTraceTopCoefficient (doubled (cap first)) ((rest.map cap).map doubled) =
    forwardRunTraceTopCoefficient (doubled first) (rest.map doubled)
  rw [← forwardRunTraceTopCoefficient_cap (doubled (cap first)),← forwardRunTraceTopCoefficient_cap (doubled first),
    cap_eq first]
  simp only [List.map_map,Function.comp_def,cap_eq]

/-- A nonzero computed coefficient rules out unit Jones for the normalized
fifth power of a forward alternating factor of squared generators. -/
theorem normalized_fifthPower_not_unitJones_of_squared_forwardTopCoefficient
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (hFirst : first.second = false) (hLast : (finalRun first rest).second = true)
    (positive : ∀ s ∈ first::rest, 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (nonzero : squaredForwardRunTopCoefficient first rest ≠ 0) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have traceEq := squaredKernel_standardTrace_of_unitJones v (kernelRunLetters (first::rest)) factor unit
  change coefficient (standardTracePolynomial (squaredRunsSeed (first::rest))) = coefficient [(2,-1)] at traceEq
  rw [squaredRunsSeed_eq_kernelRunsSeed] at traceEq
  apply kernelRunsSeed_trace_ne_of_forwardTopCoefficient (doubled first) (rest.map doubled)
    (doubled_alternating alt) hFirst ?_ ?_ nonzero traceEq
  · rwa [doubled_finalRun]
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show r ∈ (first::rest).map doubled from hr)
    change 2 ≤ 2*s.copies
    have := positive s hs
    omega

/-- Unit Jones forces the computed upper-degree coefficient to vanish. -/
theorem squared_forward_unitJones_top_coefficient_zero
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (hFirst : first.second = false) (hLast : (finalRun first rest).second = true)
    (positive : ∀ s ∈ first::rest, 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    squaredForwardRunTopCoefficient first rest = 0 := by
  by_cases zero : squaredForwardRunTopCoefficient first rest = 0
  · exact zero
  · exact False.elim (normalized_fifthPower_not_unitJones_of_squared_forwardTopCoefficient v first rest
      alt hFirst hLast positive factor zero unit)

end Jones.TL₄.FoldKernelTransfer
