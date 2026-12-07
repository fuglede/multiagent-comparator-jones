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

private theorem doubled_large (runs : List KernelRun) (large : ∀ r ∈ runs, 2 ≤ r.copies) :
    ∀ r ∈ runs.map doubled, 3 ≤ r.copies := by
  intro r mem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  change 3 ≤ 2*s.copies
  have := large s hs
  omega

/-- An alternating squared factor with compatible endpoints and at least
two squares in every run is incompatible with unit Jones. -/
theorem normalized_fifthPower_not_unitJones_of_squared_runs_all_at_least_two
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (compatible : CompatibleEndpoints first (finalRun first rest))
    (large : ∀ r ∈ first::rest, 2 ≤ r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  rw [squaredRunsSeed_eq_kernelRunsSeed] at factor
  have compatibleDoubled : CompatibleEndpoints (doubled first) (finalRun (doubled first) (rest.map doubled)) := by
    rw [doubled_finalRun]
    exact compatible
  exact normalized_fifthPower_not_unitJones_of_three_plus_kernel_runs v (doubled first) (rest.map doubled)
    (doubled_alternating alt) compatibleDoubled (doubled_large (first::rest) large) factor

private theorem alternating_final_side {first : KernelRun} {rest : List KernelRun}
    (alt : Alternating first rest) :
    (finalRun first rest).second = if rest.length % 2 = 0 then first.second else !first.second := by
  induction alt with
  | last => rfl
  | @next a b tail different _ ih =>
    have hb : b.second = !a.second := by cases ha : a.second <;> cases hb : b.second <;> simp_all
    change (finalRun b tail).second = if (tail.length + 1) % 2 = 0 then a.second else !a.second
    rw [ih, hb]
    by_cases even : tail.length % 2 = 0
    · have oddTail : (tail.length + 1) % 2 ≠ 0 := by omega
      simp [even, oddTail]
    · have evenTail : (tail.length + 1) % 2 = 0 := by omega
      simp [even, evenTail]

/-- An odd number of alternating squared runs, each containing at least
two squares, cannot give unit Jones in a normalized fifth power. -/
theorem normalized_fifthPower_not_unitJones_of_odd_squared_runs_all_at_least_two
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (oddLength : rest.length % 2 = 0)
    (large : ∀ r ∈ first::rest, 2 ≤ r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  have same : (finalRun first rest).second = first.second := by
    simpa [oddLength] using alternating_final_side alt
  apply normalized_fifthPower_not_unitJones_of_squared_runs_all_at_least_two v first rest alt _ large factor
  intro h
  exact False.elim (Bool.noConfusion (h.1.symm.trans (same.trans h.2)))

/-- If an alternating first-to-second prefix has at least two squares per
run, appending one square of the first generator still excludes unit Jones. -/
theorem normalized_fifthPower_not_unitJones_of_squared_runs_terminal_unit
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (s : Sign)
    (alt : Alternating first rest) (start : first.second = false) (ends : (finalRun first rest).second = true)
    (large : ∀ r ∈ first::rest, 2 ≤ r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed ((first::rest)++[⟨false,s,1⟩]))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  rw [squaredRunsSeed_eq_kernelRunsSeed, List.map_append] at factor
  apply normalized_fifthPower_not_unitJones_of_short_final_run v (doubled first) (rest.map doubled) s 2
    (doubled_alternating alt) start _ (doubled_large (first::rest) large) (Or.inr rfl) factor
  rwa [doubled_finalRun]

private theorem alternating_append_opposite {first : KernelRun} {rest : List KernelRun}
    (alt : Alternating first rest) (last : KernelRun) (opposite : (finalRun first rest).second ≠ last.second) :
    Alternating first (rest ++ [last]) := by
  induction alt with
  | last => exact .next opposite .last
  | next differs _ ih => exact .next differs (ih opposite)

/-- In a first-to-first alternating squared factor with unit Jones, a
first-to-second prefix must contain a run of exactly one square. -/
theorem squared_prefix_contains_unit_of_unitJones
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (s : Sign) (n : Nat)
    (alt : Alternating first rest) (start : first.second = false) (ends : (finalRun first rest).second = true)
    (positive : ∀ r ∈ first::rest, 0 < r.copies) (lastPositive : 0 < n)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed ((first::rest)++[⟨false,s,n⟩])))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    ∃ r ∈ first::rest, r.copies = 1 := by
  apply Classical.byContradiction
  intro noUnit
  have large (r : KernelRun) (mem : r ∈ first::rest) : 2 ≤ r.copies := by
    have notOne : r.copies ≠ 1 := fun one => noUnit ⟨r,mem,one⟩
    have := positive r mem
    omega
  by_cases one : n = 1
  · subst n
    exact normalized_fifthPower_not_unitJones_of_squared_runs_terminal_unit
      v first rest s alt start ends large factor unit
  · let last : KernelRun := ⟨false,s,n⟩
    have extended := alternating_append_opposite alt last (by simp [ends,last])
    have allLarge (r : KernelRun) (mem : r ∈ first::(rest++[last])) : 2 ≤ r.copies := by
      change r ∈ (first::rest)++[last] at mem
      rcases List.mem_append.mp mem with pref | tail
      · exact large r pref
      · have : r = last := by simpa using tail
        subst r
        change 2 ≤ n
        omega
    have compatible : CompatibleEndpoints first (finalRun first (rest++[last])) := by
      simp [CompatibleEndpoints,start]
    exact normalized_fifthPower_not_unitJones_of_squared_runs_all_at_least_two
      v first (rest++[last]) extended compatible allLarge factor unit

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

/-- Test a packed band whose entire width lies outside the target degrees. -/
def squaredForwardPackedBandRejectAt (width : Nat) (first : KernelRun) (rest : List KernelRun) : Bool :=
  let runs := rest.map doubled
  (decide (((first::rest).length:Int)*2+2+width-1 < squaredForwardRunDegreeBound first rest) &&
    forwardRunTracePackedBandAt width true (doubled first) runs != 0) ||
  (decide ((width:Int)-3 < squaredForwardRunReciprocalDegreeBound first rest) &&
    forwardRunTracePackedBandAt width false (doubled first) runs != 0)

/-- A unit-Jones seed passes the packed test on appropriately capped runs. -/
theorem squaredForwardPackedBandRejectAt_eq_false_of_unitJones
    (width : Nat) (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (start : first.second = false) (positive : ∀ s ∈ first::rest, 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    squaredForwardPackedBandRejectAt width (first.capCopies ((width+3)/2)) (rest.map (·.capCopies ((width+3)/2))) = false := by
  apply Bool.eq_false_iff.mpr
  intro reject
  let a := first.capCopies ((width+3)/2)
  let tail := rest.map (·.capCopies ((width+3)/2))
  change squaredForwardPackedBandRejectAt width a tail = true at reject
  unfold squaredForwardPackedBandRejectAt at reject
  dsimp only at reject
  rcases Bool.or_eq_true_iff.mp reject with up | low
  · have margin := of_decide_eq_true (Bool.and_eq_true_iff.mp up).1
    have nonzero := (Bool.and_eq_true_iff.mp up).2
    have zero := forwardRunTracePackedBandAt_eq_zero width true (doubled a) (tail.map doubled) (fun k => by
      have value := (squared_unitJones_capped_coefficients_toFirst_zero v first rest alt start positive factor unit
        width k.val k.isLt).1
      change ((first::rest).length:Int)*2+2 < squaredForwardRunDegreeBound a tail-(k.val:Int) → _ at value
      have bands := value (by
        have lengths : (a::tail).length = (first::rest).length := by simp [tail]
        rw [lengths] at margin
        have := k.isLt
        omega)
      exact bands)
    simp [zero] at nonzero
  · have margin := of_decide_eq_true (Bool.and_eq_true_iff.mp low).1
    have nonzero := (Bool.and_eq_true_iff.mp low).2
    have zero := forwardRunTracePackedBandAt_eq_zero width false (doubled a) (tail.map doubled) (fun k => by
      have value := (squared_unitJones_capped_coefficients_toFirst_zero v first rest alt start positive factor unit
        width k.val k.isLt).2
      change -2 < squaredForwardRunReciprocalDegreeBound a tail-(k.val:Int) → _ at value
      have bands := value (by have := k.isLt; omega)
      exact bands)
    simp [zero] at nonzero

/-- Reject a capped shape when a whole four-coefficient band lies outside
the target degrees and its packed residue is nonzero. -/
def squaredForwardPackedBandReject (first : KernelRun) (rest : List KernelRun) : Bool :=
  squaredForwardPackedBandRejectAt 4 first rest

/-- A unit-Jones seed passes the packed test on runs capped at three squares. -/
theorem squaredForwardPackedBandReject_eq_false_of_unitJones
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (start : first.second = false) (positive : ∀ s ∈ first::rest, 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    squaredForwardPackedBandReject (first.capCopies 3) (rest.map (·.capCopies 3)) = false :=
  squaredForwardPackedBandRejectAt_eq_false_of_unitJones 4 v first rest alt start positive factor unit

end Jones.TL₄.FoldKernelTransfer
