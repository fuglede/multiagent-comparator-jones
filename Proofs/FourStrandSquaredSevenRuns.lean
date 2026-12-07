import Proofs.FourStrandSquaredRunLeadingTrace
import Proofs.FourStrandSquaredFiveRuns
import Proofs.FourStrandFoldKernelTraceDuality

/-!
# Necessary conditions for seven alternating squared runs

For odd length, cycling the initial second-generator run through the
reference brings both endpoints onto the first generator. The selected
closing degrees then depend on the endpoint signs.
-/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- The area and exponent-difference conditions for seven squared runs
whose endpoints use the first generator. -/
theorem squared_first_seven_run_moments
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let x := a.signedCopies+c.signedCopies+e.signedCopies
    let y := b.signedCopies+d.signedCopies+f.signedCopies
    a.signedCopies*b.signedCopies+(a.signedCopies+c.signedCopies)*d.signedCopies+x*f.signedCopies = 0 ∧
      (x+g.signedCopies-y=0 ∨ x+g.signedCopies-y=1) := by
  have constraints : (kernelMoments (kernelRunLetters [a,b,c,d,e,f,g])).orderedPairs = 0 ∧ _ :=
    squaredKernel_constraints_of_unitJones v (kernelRunLetters [a,b,c,d,e,f,g]) factor unit
  have empty : kernelRunLetters [] = [] := rfl
  simp [kernelMoments_run_cons,empty,kernelMoments,ha,hb,hc,hd,he,hf,hg] at constraints
  dsimp only
  grind only

/-- A unit-Jones first-to-first seven-run seed must have a run of one
square among its first six runs. -/
theorem squared_first_seven_unitJones_has_unit_in_prefix
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    ∃ r ∈ [a,b,c,d,e,f], r.copies = 1 := by
  have alt : Alternating a [b,c,d,e,f] :=
    .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
      (.next (by simp [hd,he]) (.next (by simp [he,hf]) .last))))
  have prefixPositive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies := by
    intro r mem
    exact positive r (List.mem_append_left [g] mem)
  have endRun : (⟨false,g.sign,g.copies⟩ : KernelRun) = g := by
    cases g
    simp_all
  apply squared_prefix_contains_unit_of_unitJones v a [b,c,d,e,f] g.sign g.copies alt ha hf
    prefixPositive (positive g (by simp)) _ unit
  rw [endRun]
  exact factor

private theorem seven_degree_margins (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies) :
    16+(if a.sign = .positive ∧ g.sign = .positive then 3 else 5) ≤ squaredForwardRunDegreeBound a [b,c,d,e,f,g] ∧
      2 ≤ squaredForwardRunReciprocalDegreeBound a [b,c,d,e,f,g] := by
  let double := fun r : KernelRun => {r with copies := 2*r.copies}
  let first := double a
  let rest := [b,c,d,e,f,g].map double
  have sizes : ∀ r ∈ first::rest, 2 ≤ r.copies := by
    intro r mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show r ∈ [a,b,c,d,e,f,g].map double from mem)
    change 2 ≤ 2*s.copies
    have := positive s hs
    omega
  have firstCount : firstGeneratorRunCount (first::rest) = 4 := by
    simp [first,rest,double,firstGeneratorRunCount,ha,hb,hc,hd,he,hf,hg]
  have last : finalRun first rest = double g := rfl
  have n : (first::rest).length = 7 := rfl
  have up := runTraceDegreeBound_lower first rest sizes
  have low := runTraceReciprocalDegreeBound_lower first rest sizes
  dsimp only at up
  rw [n,last,firstCount] at up
  rw [n,firstCount] at low
  change 2*7+upperClosingDegreeToFirst g.second g.sign a.sign+4-(if g.second then 0 else 1) ≤ _ at up
  rw [hg] at up
  constructor
  · change _ ≤ forwardRunTraceDegreeBound first rest
    cases aSign : a.sign <;> cases gSign : g.sign <;>
      simp [upperClosingDegreeToFirst,aSign,gSign] at up ⊢ <;> omega
  · exact low

/-- Unit Jones forces the first three upper coefficients for seven runs
with positive endpoints, or five if at least one endpoint is negative.
It also forces the first four lower coefficients. Both tests can use the
run lengths capped at `(width+3)/2` in square units. -/
theorem squared_first_seven_unitJones_capped_bands_zero
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient)
    (width k : Nat) (inside : k < width) :
    let cap := fun r : KernelRun => r.capCopies ((width+3)/2)
    let rest := [b,c,d,e,f,g].map cap
    (k < (if a.sign = .positive ∧ g.sign = .positive then 3 else 5) →
      (squaredForwardRunBandCoefficients (cap a) rest width)[k] = 0) ∧
    (k < 4 → (squaredForwardRunLowerCoefficients (cap a) rest width)[k] = 0) := by
  let cap := fun r : KernelRun => r.capCopies ((width+3)/2)
  let rest := [b,c,d,e,f,g].map cap
  have alt : Alternating a [b,c,d,e,f,g] :=
    .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
      (.next (by simp [hd,he]) (.next (by simp [he,hf]) (.next (by simp [hf,hg]) .last)))))
  have cappedPositive : ∀ r ∈ [cap a,cap b,cap c,cap d,cap e,cap f,cap g], 0 < r.copies := by
    intro r mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show r ∈ [a,b,c,d,e,f,g].map cap from mem)
    change 0 < min s.copies ((width+3)/2)
    have := positive s hs
    omega
  obtain ⟨up,low⟩ := seven_degree_margins (cap a) (cap b) (cap c) (cap d) (cap e) (cap f) (cap g)
    ha hb hc hd he hf hg cappedPositive
  obtain ⟨upper,lower⟩ := squared_unitJones_capped_coefficients_toFirst_zero v a [b,c,d,e,f,g] alt ha positive factor unit width k inside
  change (16 < squaredForwardRunDegreeBound (cap a) rest-(k:Int)) → _ at upper
  change (-2 < squaredForwardRunReciprocalDegreeBound (cap a) rest-(k:Int)) → _ at lower
  constructor
  · intro test
    apply upper
    change 16+(if a.sign = .positive ∧ g.sign = .positive then 3 else 5) ≤ squaredForwardRunDegreeBound (cap a) rest at up
    cases aSign : a.sign <;> cases gSign : g.sign <;> simp [aSign,gSign] at up test <;> omega
  · intro test
    apply lower
    change 2 ≤ squaredForwardRunReciprocalDegreeBound (cap a) rest at low
    omega

/-- Cycling the first run in the second-to-second order gives the
first-to-first order with the sign of that run flipped at the end. -/
theorem squared_second_seven_unitJones_cycle
    (v : BraidWord 3) (a b c d e f g : KernelRun) (ha : a.second = true)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let final : KernelRun := ⟨false,a.sign.flip,a.copies⟩
    let seed := squaredRunsSeed [b,c,d,e,f,g,final]
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 seed).flatten⟩ = oneCoefficient := by
  have front : a = ⟨true,a.sign,a.copies⟩ := by cases a; simp_all
  have source := factor.trans (congrArg (fun r => ArtinWord.ofWord (squaredRunsSeed [r,b,c,d,e,f,g])) front)
  have cycle := source ▸ squaredRunsSeed_cycle_second a.sign a.copies [b,c,d,e,f,g]
  exact (jonesCoefficient_markov (signedFullTwist_power_markov_of_cyclic cycle (-2) 5)).symm.trans unit

/-- Within the first-to-first order, trace duality followed by cycling
reverses, interchanges and negates the first six runs. It fixes the final
run and preserves unit Jones for the normalized fifth power. -/
theorem squared_first_seven_unitJones_dual_prefix
    (v : BraidWord 3) (a b c d e f g : KernelRun) (hg : g.second = false)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 seed).flatten⟩ = oneCoefficient := by
  have cycle : ArtinWord.Cyclic (ArtinWord.ofWord v) (ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :=
    factor ▸ .refl _
  have original := (jonesCoefficient_markov
    (signedFullTwist_power_markov_of_cyclic cycle (-2) 5)).symm.trans unit
  have dual := (squaredRunsSeed_dual_unitJones [a,b,c,d,e,f,g]).mp original
  let dualSeed := squaredRunsSeed [g.dual,f.dual,e.dual,d.dual,c.dual,b.dual,a.dual]
  change jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 dualSeed).flatten⟩ = oneCoefficient at dual
  have cycled := squared_second_seven_unitJones_cycle dualSeed g.dual f.dual e.dual d.dual c.dual b.dual a.dual
    (by simp [KernelRun.dual,hg]) rfl dual
  have final : (⟨false,g.dual.sign.flip,g.dual.copies⟩ : KernelRun) = g := by
    obtain ⟨side,sign,copies⟩ := g
    change side = false at hg
    subst side
    cases sign <;> rfl
  simpa only [final] using cycled

private theorem seven_pattern_lower_nonzero :
    (squaredForwardRunLowerCoefficients ⟨false,.positive,1⟩
      [⟨true,.positive,2⟩,⟨false,.negative,2⟩,⟨true,.positive,2⟩,⟨false,.positive,2⟩,
        ⟨true,.negative,1⟩,⟨false,.positive,2⟩] 2)[1] ≠ 0 := by decide +kernel

/-- The lower band excludes signed square exponents of the form
`(1,b,-c,d,e,-1,g)` with `b,c,d,e,g` all at least two. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_run_pattern
    (v : BraidWord 3) (b c d e g : Nat) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) (hg : 2 ≤ g)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed
      [⟨false,.positive,1⟩,⟨true,.positive,b⟩,⟨false,.negative,c⟩,⟨true,.positive,d⟩,⟨false,.positive,e⟩,
        ⟨true,.negative,1⟩,⟨false,.positive,g⟩])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let r₁ : KernelRun := ⟨false,.positive,1⟩
  let r₂ : KernelRun := ⟨true,.positive,b⟩
  let r₃ : KernelRun := ⟨false,.negative,c⟩
  let r₄ : KernelRun := ⟨true,.positive,d⟩
  let r₅ : KernelRun := ⟨false,.positive,e⟩
  let r₆ : KernelRun := ⟨true,.negative,1⟩
  let r₇ : KernelRun := ⟨false,.positive,g⟩
  have positive : ∀ r ∈ [r₁,r₂,r₃,r₄,r₅,r₆,r₇], 0 < r.copies := by
    intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp [r₁,r₂,r₃,r₄,r₅,r₆,r₇] <;> omega
  have zero := (squared_first_seven_unitJones_capped_bands_zero v r₁ r₂ r₃ r₄ r₅ r₆ r₇
    rfl rfl rfl rfl rfl rfl rfl positive factor unit 2 1 (by decide)).2 (by decide)
  change (squaredForwardRunLowerCoefficients (r₁.capCopies 2)
    ([r₂,r₃,r₄,r₅,r₆,r₇].map fun r => r.capCopies 2) 2)[1] = 0 at zero
  exact seven_pattern_lower_nonzero (by
    simpa [r₁,r₂,r₃,r₄,r₅,r₆,r₇,KernelRun.capCopies,Nat.min_eq_right hb,Nat.min_eq_right hc,
      Nat.min_eq_right hd,Nat.min_eq_right he,Nat.min_eq_right hg] using zero)

end Jones.TL₄.FoldKernelTransfer
