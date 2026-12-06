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

/-- The coefficient `k` degrees below the selected upper degree for
forward alternating squared runs. -/
def squaredForwardRunBandCoefficient (first : KernelRun) (rest : List KernelRun) (k : Nat) : Int :=
  forwardRunTraceBandCoefficient (doubled first) (rest.map doubled) k

/-- For offset `k`, replacing any run by at most `(k+4)/2` squares
preserves the computed coefficient. -/
theorem squaredForwardRunBandCoefficient_cap (first : KernelRun) (rest : List KernelRun) (k : Nat) :
    let cap := fun r : KernelRun => r.capCopies ((k+4)/2)
    squaredForwardRunBandCoefficient (cap first) (rest.map cap) k = squaredForwardRunBandCoefficient first rest k := by
  let cap := fun r : KernelRun => r.capCopies ((k+4)/2)
  have cap_eq (r : KernelRun) : (doubled (cap r)).capCopies (k+3) = (doubled r).capCopies (k+3) := by
    show {r with copies := min (2*min r.copies ((k+4)/2)) (k+3)} = {r with copies := min (2*r.copies) (k+3)}
    congr 1
    omega
  change forwardRunTraceBandCoefficient (doubled (cap first)) ((rest.map cap).map doubled) k =
    forwardRunTraceBandCoefficient (doubled first) (rest.map doubled) k
  rw [← forwardRunTraceBandCoefficient_cap (doubled (cap first)) _ k k (Nat.le_refl k),
    ← forwardRunTraceBandCoefficient_cap (doubled first) _ k k (Nat.le_refl k),cap_eq first]
  simp only [List.map_map,Function.comp_def,cap_eq]

/-- Compute the first `width` coefficients of the upper band for squared runs. -/
def squaredForwardRunBandCoefficients (first : KernelRun) (rest : List KernelRun) (width : Nat) : Vector Int width :=
  forwardRunTraceBandCoefficients (doubled first) (rest.map doubled) width

theorem squaredForwardRunBandCoefficients_get (first : KernelRun) (rest : List KernelRun) (width k : Nat)
    (inside : k < width) : (squaredForwardRunBandCoefficients first rest width)[k] =
      squaredForwardRunBandCoefficient first rest k :=
  forwardRunTraceBandCoefficients_get (doubled first) (rest.map doubled) width k inside

/-- The first `width` coefficients only require run lengths up to
`(width+3)/2` squares. -/
theorem squaredForwardRunBandCoefficients_cap (first : KernelRun) (rest : List KernelRun) (width : Nat) :
    let cap := fun r : KernelRun => r.capCopies ((width+3)/2)
    squaredForwardRunBandCoefficients (cap first) (rest.map cap) width = squaredForwardRunBandCoefficients first rest width := by
  let cap := fun r : KernelRun => r.capCopies ((width+3)/2)
  apply Vector.ext
  intro k inside
  have le : (k+4)/2 ≤ (width+3)/2 := by omega
  let capAtK := fun r : KernelRun => r.capCopies ((k+4)/2)
  have capEq (r : KernelRun) : capAtK (cap r) = capAtK r := by
    simp [capAtK,cap,KernelRun.capCopies,Nat.min_assoc,Nat.min_eq_right le]
  rw [squaredForwardRunBandCoefficients_get _ _ _ _ inside,squaredForwardRunBandCoefficients_get _ _ _ _ inside]
  rw [← squaredForwardRunBandCoefficient_cap (cap first),← squaredForwardRunBandCoefficient_cap first]
  change squaredForwardRunBandCoefficient (capAtK (cap first)) ((rest.map cap).map capAtK) k =
    squaredForwardRunBandCoefficient (capAtK first) (rest.map capAtK) k
  simp only [List.map_map,Function.comp_def,capEq]

private theorem firstGeneratorRunCount_doubled (runs : List KernelRun) :
    firstGeneratorRunCount (runs.map doubled) = firstGeneratorRunCount runs := by
  induction runs with
  | nil => rfl
  | cons x rest ih =>
    cases h : x.second <;> simp [firstGeneratorRunCount,doubled,h] at * <;> exact ih

/-- For unit Jones, all offsets below two plus the number of first-generator
runs must vanish in the cleared trace's upper coefficient band. -/
theorem squared_forward_unitJones_band_coefficient_zero
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (hFirst : first.second = false) (hLast : (finalRun first rest).second = true)
    (positive : ∀ s ∈ first::rest, 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient)
    (k : Nat) (within : k < firstGeneratorRunCount (first::rest)+2) :
    squaredForwardRunBandCoefficient first rest k = 0 := by
  by_cases zero : squaredForwardRunBandCoefficient first rest k = 0
  · exact zero
  exfalso
  have traceEq := squaredKernel_standardTrace_of_unitJones v (kernelRunLetters (first::rest)) factor unit
  change coefficient (standardTracePolynomial (squaredRunsSeed (first::rest))) = coefficient [(2,-1)] at traceEq
  rw [squaredRunsSeed_eq_kernelRunsSeed] at traceEq
  have last : (finalRun (doubled first) (rest.map doubled)).second = true := by rwa [doubled_finalRun]
  have sizes : ∀ s ∈ doubled first :: rest.map doubled, 2 ≤ s.copies := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show r ∈ (first::rest).map doubled from hr)
    change 2 ≤ 2*s.copies
    have := positive s hs
    omega
  have lower := forwardRunTraceDegreeBound_lower (doubled first) (rest.map doubled) last sizes
  have count : firstGeneratorRunCount (doubled first :: rest.map doubled) = firstGeneratorRunCount (first::rest) :=
    firstGeneratorRunCount_doubled (first::rest)
  have above : (((doubled first :: rest.map doubled).length):Int)*2+2 <
      forwardRunTraceDegreeBound (doubled first) (rest.map doubled)-(k:Int) := by
    rw [count] at lower
    omega
  exact kernelRunsSeed_trace_ne_of_forwardBandCoefficient (doubled first) (rest.map doubled)
    (doubled_alternating alt) hFirst last sizes k above zero traceEq

/-- The lower coefficient band of an alternating squared-generator factor. -/
def squaredForwardRunLowerCoefficients (first : KernelRun) (rest : List KernelRun) (width : Nat) : Vector Int width :=
  forwardRunTraceLowerCoefficients (doubled first) (rest.map doubled) width

/-- The first `width` coefficients at the lower end need only copies up
to `(width+3)/2` in square units. -/
theorem squaredForwardRunLowerCoefficients_cap (first : KernelRun) (rest : List KernelRun) (width : Nat) :
    let cap := fun r : KernelRun => r.capCopies ((width+3)/2)
    squaredForwardRunLowerCoefficients (cap first) (rest.map cap) width = squaredForwardRunLowerCoefficients first rest width := by
  let cap := fun r : KernelRun => r.capCopies ((width+3)/2)
  have capEq (r : KernelRun) : (doubled (cap r)).capCopies (width+2) = (doubled r).capCopies (width+2) := by
    change {r with copies := min (2*min r.copies ((width+3)/2)) (width+2)} =
      {r with copies := min (2*r.copies) (width+2)}
    congr 1
    omega
  change forwardRunTraceLowerCoefficients (doubled (cap first)) ((rest.map cap).map doubled) width =
    forwardRunTraceLowerCoefficients (doubled first) (rest.map doubled) width
  rw [← forwardRunTraceLowerCoefficients_cap (doubled (cap first)),← forwardRunTraceLowerCoefficients_cap (doubled first)]
  change forwardRunTraceLowerCoefficients ((doubled (cap first)).capCopies (width+2))
      (((rest.map cap).map doubled).map fun r => r.capCopies (width+2)) width =
    forwardRunTraceLowerCoefficients ((doubled first).capCopies (width+2))
      ((rest.map doubled).map fun r => r.capCopies (width+2)) width
  simp only [List.map_map,Function.comp_def,capEq]

/-- For unit Jones, the calculated lower coefficient vanishes at each
offset up to the number of second-generator runs. -/
theorem squared_forward_unitJones_lower_coefficient_zero
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (hFirst : first.second = false) (hLast : (finalRun first rest).second = true)
    (positive : ∀ s ∈ first::rest, 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient)
    (width k : Nat) (inside : k < width) (within : k+firstGeneratorRunCount (first::rest) < (first::rest).length+1) :
    (squaredForwardRunLowerCoefficients first rest width)[k] = 0 := by
  have traceEq := squaredKernel_standardTrace_of_unitJones v (kernelRunLetters (first::rest)) factor unit
  change coefficient (standardTracePolynomial (squaredRunsSeed (first::rest))) = coefficient [(2,-1)] at traceEq
  rw [squaredRunsSeed_eq_kernelRunsSeed] at traceEq
  have last : (finalRun (doubled first) (rest.map doubled)).second = true := by rwa [doubled_finalRun]
  have sizes : ∀ s ∈ doubled first :: rest.map doubled, 2 ≤ s.copies := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show r ∈ (first::rest).map doubled from hr)
    change 2 ≤ 2*s.copies
    have := positive s hs
    omega
  have lower := forwardRunTraceReciprocalDegreeBound_lower (doubled first) (rest.map doubled) last sizes
  have count : firstGeneratorRunCount (doubled first :: rest.map doubled) = firstGeneratorRunCount (first::rest) :=
    firstGeneratorRunCount_doubled (first::rest)
  have size : (doubled first :: rest.map doubled).length = (first::rest).length := by simp
  have above : -2 < forwardRunTraceReciprocalDegreeBound (doubled first) (rest.map doubled)-(k:Int) := by
    rw [count,size] at lower
    omega
  exact kernelRunsSeed_lowerCoefficient_zero (doubled first) (rest.map doubled)
    (doubled_alternating alt) hFirst last sizes width k inside above traceEq

/-- The selected upper degree after clearing the basis factor per squared run. -/
def squaredForwardRunDegreeBound (first : KernelRun) (rest : List KernelRun) : Int :=
  forwardRunTraceDegreeBound (doubled first) (rest.map doubled)

/-- The reciprocal upper degree after clearing the basis factor per squared run. -/
def squaredForwardRunReciprocalDegreeBound (first : KernelRun) (rest : List KernelRun) : Int :=
  forwardRunTraceReciprocalDegreeBound (doubled first) (rest.map doubled)

private theorem doubled_capCopies (r : KernelRun) (cap : Nat) :
    doubled (r.capCopies cap) = (doubled r).capCopies (2*cap) := by
  change {r with copies := 2*min r.copies cap} = {r with copies := min (2*r.copies) (2*cap)}
  congr 1
  omega

/-- For either end of the trace, a capped calculation can certify any
coefficient outside the target range as measured by the capped degree
itself. The first run uses the first generator and the last run can use
either generator. The cap permits wider bands on patterns with longer runs. -/
theorem squared_unitJones_capped_coefficients_toFirst_zero
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (hFirst : first.second = false)
    (positive : ∀ s ∈ first::rest, 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient)
    (width k : Nat) (inside : k < width) :
    let cap := fun r : KernelRun => r.capCopies ((width+3)/2)
    (((first::rest).length:Int)*2+2 < squaredForwardRunDegreeBound (cap first) (rest.map cap)-(k:Int) →
      (squaredForwardRunBandCoefficients (cap first) (rest.map cap) width)[k] = 0) ∧
    (-2 < squaredForwardRunReciprocalDegreeBound (cap first) (rest.map cap)-(k:Int) →
      (squaredForwardRunLowerCoefficients (cap first) (rest.map cap) width)[k] = 0) := by
  let size := (width+3)/2
  let cap := fun r : KernelRun => r.capCopies size
  have traceEq := squaredKernel_standardTrace_of_unitJones v (kernelRunLetters (first::rest)) factor unit
  change coefficient (standardTracePolynomial (squaredRunsSeed (first::rest))) = coefficient [(2,-1)] at traceEq
  rw [squaredRunsSeed_eq_kernelRunsSeed] at traceEq
  have sizes : ∀ s ∈ doubled first :: rest.map doubled, 2 ≤ s.copies := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show r ∈ (first::rest).map doubled from hr)
    change 2 ≤ 2*s.copies
    have := positive s hs
    omega
  have mapCap : (rest.map cap).map doubled = (rest.map doubled).map (fun r => r.capCopies (2*size)) := by
    simp [cap,List.map_map,Function.comp_def,doubled_capCopies]
  have headCap : doubled (cap first) = (doubled first).capCopies (2*size) := doubled_capCopies first size
  constructor
  · intro test
    change ((first::rest).length:Int)*2+2 < squaredForwardRunDegreeBound (cap first) (rest.map cap)-(k:Int) at test
    have mono : squaredForwardRunDegreeBound (cap first) (rest.map cap) ≤
        forwardRunTraceDegreeBound (doubled first) (rest.map doubled) := by
      unfold squaredForwardRunDegreeBound
      rw [headCap,mapCap]
      exact forwardRunTraceDegreeBound_cap_le _ _ _
    have above : (((doubled first :: rest.map doubled).length):Int)*2+2 <
        forwardRunTraceDegreeBound (doubled first) (rest.map doubled)-(k:Int) := by
      simp only [List.length_cons,List.length_map,Int.natCast_add,Int.natCast_one] at test ⊢
      omega
    have clipped := squaredForwardRunBandCoefficients_cap first rest width
    rw [clipped,squaredForwardRunBandCoefficients_get _ _ _ _ inside]
    by_cases zero : squaredForwardRunBandCoefficient first rest k = 0
    · exact zero
    · exact False.elim (kernelRunsSeed_trace_ne_of_bandCoefficientToFirst (doubled first) (rest.map doubled)
        (doubled_alternating alt) hFirst sizes k above zero traceEq)
  · intro test
    change -2 < squaredForwardRunReciprocalDegreeBound (cap first) (rest.map cap)-(k:Int) at test
    have mono : squaredForwardRunReciprocalDegreeBound (cap first) (rest.map cap) ≤
        forwardRunTraceReciprocalDegreeBound (doubled first) (rest.map doubled) := by
      unfold squaredForwardRunReciprocalDegreeBound
      rw [headCap,mapCap]
      exact forwardRunTraceReciprocalDegreeBound_cap_le _ _ _
    have above : -2 < forwardRunTraceReciprocalDegreeBound (doubled first) (rest.map doubled)-(k:Int) := by omega
    have clipped := squaredForwardRunLowerCoefficients_cap first rest width
    rw [clipped]
    exact kernelRunsSeed_lowerCoefficient_zeroToFirst (doubled first) (rest.map doubled)
      (doubled_alternating alt) hFirst sizes width k inside above traceEq

/-- Specialize the capped certificate to the first-to-second order. -/
theorem squared_forward_unitJones_capped_coefficients_zero
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (hFirst : first.second = false) (_hLast : (finalRun first rest).second = true)
    (positive : ∀ s ∈ first::rest, 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient)
    (width k : Nat) (inside : k < width) :
    let cap := fun r : KernelRun => r.capCopies ((width+3)/2)
    (((first::rest).length:Int)*2+2 < squaredForwardRunDegreeBound (cap first) (rest.map cap)-(k:Int) →
      (squaredForwardRunBandCoefficients (cap first) (rest.map cap) width)[k] = 0) ∧
    (-2 < squaredForwardRunReciprocalDegreeBound (cap first) (rest.map cap)-(k:Int) →
      (squaredForwardRunLowerCoefficients (cap first) (rest.map cap) width)[k] = 0) :=
  squared_unitJones_capped_coefficients_toFirst_zero v first rest alt hFirst positive factor unit width k inside

end Jones.TL₄.FoldKernelTransfer
