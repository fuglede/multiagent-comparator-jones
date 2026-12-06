import Proofs.FourStrandFoldKernelSquaredMoments

/-!
# Mixed signs and short lists of squared kernel runs

For factors in the squared generators, the derivative condition forces
the signed ordered-pair count to vanish. Three alternating nonempty
runs have exactly one contributing product. The same holds for four
runs which begin with the second generator and end with the first.
-/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- The letters represented by a list of runs. -/
def kernelRunLetters (runs : List KernelRun) : List KernelLetter :=
  runs.flatMap (fun r => List.replicate r.copies (r.second,r.sign))

/-- The seed for runs counted in squared letters of the two generators. -/
def squaredRunsSeed (runs : List KernelRun) : BraidWord 3 :=
  kernelLettersWord (squareLetters (kernelRunLetters runs)) ++ fifthPowerReferenceSeed .positive

private theorem squareLetters_replicate (g : KernelLetter) (n : Nat) :
    squareLetters (List.replicate n g) = List.replicate (2*n) g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change g::g::squareLetters (List.replicate n g) = _
    rw [ih,show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ]

private theorem kernelLettersWord_runs (runs : List KernelRun) :
    kernelLettersWord (kernelRunLetters runs) = kernelRunsWord runs := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    change kernelLettersWord (List.replicate r.copies (r.second,r.sign) ++ kernelRunLetters rs) = _
    rw [kernelLettersWord_append,kernelLettersWord_replicate,ih]
    rfl

/-- Doubling each run gives the same word as expanding the squared letters. -/
theorem squaredRunsSeed_eq_kernelRunsSeed (runs : List KernelRun) :
    squaredRunsSeed runs = kernelRunsSeed (runs.map fun r => { r with copies := 2*r.copies }) := by
  have doubled : squareLetters (kernelRunLetters runs) =
      kernelRunLetters (runs.map fun r => { r with copies := 2*r.copies }) := by
    induction runs with
    | nil => rfl
    | cons r rs ih =>
      change squareLetters (List.replicate r.copies (r.second,r.sign) ++ kernelRunLetters rs) =
        List.replicate (2*r.copies) (r.second,r.sign) ++ _
      simp only [squareLetters,List.flatMap_append]
      change squareLetters (List.replicate r.copies (r.second,r.sign)) ++ squareLetters (kernelRunLetters rs) = _
      rw [squareLetters_replicate,ih]
      rfl
  rw [squaredRunsSeed,doubled,kernelLettersWord_runs]
  rfl

/-- The signed exponent of a run, in the units used to write the run. -/
def KernelRun.signedCopies (r : KernelRun) : Int := r.sign.exponent*r.copies

private theorem kernelMoments_replicate_append (g : KernelLetter) (n : Nat) (tail : List KernelLetter) :
    let m := kernelMoments tail
    let e := g.2.exponent*(n:Int)
    kernelMoments (List.replicate n g++tail) =
      if g.1 then ⟨m.firstSum,m.secondSum+e,m.orderedPairs⟩
      else ⟨m.firstSum+e,m.secondSum,m.orderedPairs+e*m.secondSum⟩ := by
  obtain ⟨side,sg⟩ := g
  cases side <;> induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change (kernelMoments (List.replicate n _ ++ tail)).prepend _ = _
    rw [ih]
    simp [KernelMoments.prepend,Int.natCast_add]
    all_goals grind only

/-- Prefixing a run has the same moment rule as prefixing a letter, with
its signed number of copies as the weight. -/
theorem kernelMoments_run_cons (r : KernelRun) (rest : List KernelRun) :
    let m := kernelMoments (kernelRunLetters rest)
    let e := r.signedCopies
    kernelMoments (kernelRunLetters (r::rest)) =
      if r.second then ⟨m.firstSum,m.secondSum+e,m.orderedPairs⟩
      else ⟨m.firstSum+e,m.secondSum,m.orderedPairs+e*m.secondSum⟩ :=
  kernelMoments_replicate_append (r.second,r.sign) r.copies (kernelRunLetters rest)

private theorem kernelRunLetters_nil : kernelRunLetters [] = [] := rfl

/-- A nonempty signed run has nonzero exponent. -/
theorem KernelRun.signedCopies_ne_zero (r : KernelRun) (positive : 0 < r.copies) : r.signedCopies ≠ 0 := by
  have sign : r.sign.exponent ≠ 0 := by cases r.sign <;> simp [Sign.exponent]
  exact Int.mul_ne_zero sign (by omega)

/-- Squared factors with three alternating nonempty runs cannot have
unit Jones, including runs of just two kernel letters. -/
theorem normalized_fifthPower_not_unitJones_of_squared_three_runs
    (v : BraidWord 3) (a b c : KernelRun) (ab : a.second ≠ b.second) (bc : b.second ≠ c.second)
    (apos : 0 < a.copies) (bpos : 0 < b.copies) (cpos : 0 < c.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have zero := (squaredKernel_constraints_of_unitJones v (kernelRunLetters [a,b,c]) factor unit).1
  have an := a.signedCopies_ne_zero apos
  have bn := b.signedCopies_ne_zero bpos
  have cn := c.signedCopies_ne_zero cpos
  cases ha : a.second <;> cases hb : b.second <;> cases hc : c.second <;>
    first | exact False.elim (ab (ha.trans hb.symm)) | exact False.elim (bc (hb.trans hc.symm)) |
      (change (kernelMoments (kernelRunLetters [a,b,c])).orderedPairs = 0 at zero;
        simp [kernelMoments_run_cons,kernelRunLetters_nil,kernelMoments,ha,hb,hc] at zero;
        first | exact Int.mul_ne_zero an bn zero | exact Int.mul_ne_zero bn cn zero)

/-- Four squared runs in second-first-second-first order also have a
nonzero ordered-pair count, contributed by the middle two runs. -/
theorem normalized_fifthPower_not_unitJones_of_squared_reverse_four_runs
    (v : BraidWord 3) (a b c d : KernelRun)
    (ha : a.second = true) (hb : b.second = false) (hc : c.second = true) (hd : d.second = false)
    (bpos : 0 < b.copies) (cpos : 0 < c.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have zero := (squaredKernel_constraints_of_unitJones v (kernelRunLetters [a,b,c,d]) factor unit).1
  have bn := b.signedCopies_ne_zero bpos
  have cn := c.signedCopies_ne_zero cpos
  change (kernelMoments (kernelRunLetters [a,b,c,d])).orderedPairs = 0 at zero
  simp [kernelMoments_run_cons,kernelRunLetters_nil,kernelMoments,ha,hb,hc,hd] at zero
  exact Int.mul_ne_zero bn cn zero

/-- Fixed signs in each squared generator force reverse order whenever
the normalized fifth power has unit Jones. -/
theorem normalized_fifthPower_isUnknot_of_squared_fixed_signs
    (v : BraidWord 3) (letters : List KernelLetter) (s h : Sign)
    (fixed : ∀ g ∈ letters, g.2 = if g.1 then h else s)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord
      (kernelLettersWord (squareLetters letters) ++ fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  have zero := (squaredKernel_constraints_of_unitJones v letters factor unit).1
  obtain ⟨n,m,shape⟩ := kernelOrders_shape_of_zero_of_fixed_signs s h letters fixed zero
  have doubled : squareLetters letters = List.replicate (2*n) (true,h) ++ List.replicate (2*m) (false,s) := by
    rw [shape]
    simp only [squareLetters,List.flatMap_append]
    change squareLetters (List.replicate n (true,h)) ++ squareLetters (List.replicate m (false,s)) = _
    rw [squareLetters_replicate,squareLetters_replicate]
  apply normalized_fifthPower_isUnknot_of_reverse_twoRun_kernel_factor v s h (2*m) (2*n) ?_ unit
  rwa [doubled,kernelLettersWord_append,kernelLettersWord_replicate,kernelLettersWord_replicate,
    ArtinWord.ofWord_append,ArtinWord.ofWord_append] at factor

/-- The fixed-sign squared result also holds in the mirrored kernel. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_squared_fixed_signs
    (v : BraidWord 3) (letters : List KernelLetter) (s h : Sign)
    (fixed : ∀ g ∈ letters, g.2 = if g.1 then h else s)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord
      (kernelLettersWord (squareLetters letters) ++ fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro target targetUnit
  exact normalized_fifthPower_isUnknot_of_squared_fixed_signs (v.map Crossing.mirror) letters s h fixed factor targetUnit

/-- The two derivative equations specialize to explicit integer constraints
for four squared runs in first-second-first-second order. -/
theorem squared_forward_four_run_moments
    (v : BraidWord 3) (a b c d : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false) (hd : d.second = true)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let x := a.signedCopies + c.signedCopies
    let y := b.signedCopies + d.signedCopies
    a.signedCopies*y+c.signedCopies*d.signedCopies = 0 ∧ (x-y=0 ∨ x-y=1) := by
  have constraints : (kernelMoments (kernelRunLetters [a,b,c,d])).orderedPairs = 0 ∧ _ :=
    squaredKernel_constraints_of_unitJones v (kernelRunLetters [a,b,c,d]) factor unit
  simp [kernelMoments_run_cons,kernelRunLetters_nil,kernelMoments,ha,hb,hc,hd] at constraints
  dsimp only
  grind only

/-- The area and exponent-difference conditions for five squared runs in
first-second-first-second-first order. -/
theorem squared_forward_five_run_moments
    (v : BraidWord 3) (a b c d e : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let x := a.signedCopies+c.signedCopies+e.signedCopies
    let y := b.signedCopies+d.signedCopies
    a.signedCopies*y+c.signedCopies*d.signedCopies = 0 ∧ (x-y=0 ∨ x-y=1) := by
  have constraints : (kernelMoments (kernelRunLetters [a,b,c,d,e])).orderedPairs = 0 ∧ _ :=
    squaredKernel_constraints_of_unitJones v (kernelRunLetters [a,b,c,d,e]) factor unit
  simp [kernelMoments_run_cons,kernelRunLetters_nil,kernelMoments,ha,hb,hc,hd,he] at constraints
  dsimp only
  grind only

/-- The area and exponent-difference conditions for six squared runs in
first-second-first-second-first-second order. -/
theorem squared_forward_six_run_moments
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let x := a.signedCopies+c.signedCopies+e.signedCopies
    let y := b.signedCopies+d.signedCopies+f.signedCopies
    a.signedCopies*b.signedCopies+(a.signedCopies+c.signedCopies)*d.signedCopies+x*f.signedCopies = 0 ∧
      (x-y=0 ∨ x-y=1) := by
  have constraints : (kernelMoments (kernelRunLetters [a,b,c,d,e,f])).orderedPairs = 0 ∧ _ :=
    squaredKernel_constraints_of_unitJones v (kernelRunLetters [a,b,c,d,e,f]) factor unit
  simp [kernelMoments_run_cons,kernelRunLetters_nil,kernelMoments,ha,hb,hc,hd,he,hf] at constraints
  dsimp only
  grind only

/-- The three-run obstruction transfers to the negative reference. -/
theorem normalized_fifthPower_not_unitJones_of_mirrored_squared_three_runs
    (v : BraidWord 3) (a b c : KernelRun) (ab : a.second ≠ b.second) (bc : b.second ≠ c.second)
    (apos : 0 < a.copies) (bpos : 0 < b.copies) (cpos : 0 < c.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed [a,b,c])) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  exact normalized_fifthPower_not_unitJones_of_squared_three_runs (v.map Crossing.mirror)
    a b c ab bc apos bpos cpos factor (normalized_fifthPower_mirror_unit v unit)

/-- The reverse four-run obstruction transfers to the negative reference. -/
theorem normalized_fifthPower_not_unitJones_of_mirrored_squared_reverse_four_runs
    (v : BraidWord 3) (a b c d : KernelRun)
    (ha : a.second = true) (hb : b.second = false) (hc : c.second = true) (hd : d.second = false)
    (bpos : 0 < b.copies) (cpos : 0 < c.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d])) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  exact normalized_fifthPower_not_unitJones_of_squared_reverse_four_runs (v.map Crossing.mirror)
    a b c d ha hb hc hd bpos cpos factor (normalized_fifthPower_mirror_unit v unit)

end Jones.TL₄.FoldKernelTransfer
