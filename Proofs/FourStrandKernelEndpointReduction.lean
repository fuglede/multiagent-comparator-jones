import Proofs.FourStrandLongKernelRuns
import Proofs.FourStrandTwoRunKernel

/-!
# Cancelling a second-generator prefix against a first-generator suffix

The positive reference conjugates a power of the second kernel
generator into the opposite power of the first. Moving the first run
through the reference therefore subtracts its exponent from the final
first-generator run.
-/

namespace Jones.TL₄.FoldKernelTransfer

open ArtinWord (ofWord ofWord_append Cyclic conjugate conjugate_mul_self
  mul_assoc mul_one one_mul inv_mul mul_inv)

private abbrev reference := ofWord (fifthPowerReferenceSeed .positive)
private abbrev xPower (s : Sign) (n : Nat) := ofWord (KernelRun.word ⟨false,s,n⟩)
private abbrev yPower (s : Sign) (n : Nat) := ofWord (KernelRun.word ⟨true,s,n⟩)

private theorem xPower_add (s : Sign) (n m : Nat) : xPower s (n+m) = xPower s n*xPower s m := by
  change ofWord (List.replicate (n+m) (foldKernelFirstWord s)).flatten =
    ofWord (List.replicate n (foldKernelFirstWord s)).flatten*ofWord (List.replicate m (foldKernelFirstWord s)).flatten
  rw [← List.replicate_append_replicate,List.flatten_append,ofWord_append]

private theorem xPower_one (s : Sign) : xPower s 1 = ofWord (foldKernelFirstWord s) := by
  change ofWord (foldKernelFirstWord s++[]) = _
  rw [List.append_nil]

private theorem xPower_flip_cancel (s : Sign) (n : Nat) : xPower s n*xPower s.flip n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1 = 1+n by omega,xPower_add s 1 n,show 1+n = n+1 by omega,xPower_add s.flip n 1,
      mul_assoc,← mul_assoc (xPower s n),ih,one_mul,xPower_one,xPower_one,
      ofWord_foldKernelFirstWord,ofWord_foldKernelFirstWord]
    cases s
    · exact mul_inv _
    · exact inv_mul _

private theorem xPower_sub_right (s : Sign) (n m : Nat) (le : m ≤ n) :
    xPower s n*xPower s.flip m = xPower s (n-m) := by
  have split : xPower s n = xPower s (n-m)*xPower s m :=
    (congrArg (xPower s) (show n = (n-m)+m by omega)).trans (xPower_add s (n-m) m)
  rw [split]
  rw [mul_assoc,xPower_flip_cancel,mul_one]

private theorem xPower_sub_left (s : Sign) (n m : Nat) (le : n ≤ m) :
    xPower s n*xPower s.flip m = xPower s.flip (m-n) := by
  have split : xPower s.flip m = xPower s.flip n*xPower s.flip (m-n) :=
    (congrArg (xPower s.flip) (show m = n+(m-n) by omega)).trans (xPower_add s.flip n (m-n))
  rw [split]
  rw [← mul_assoc,xPower_flip_cancel,one_mul]

/-- The product of two even first-generator powers is again an even
first-generator power. The returned exponent may be zero. -/
theorem doubled_firstRun_merge (s h : Sign) (n m : Nat) :
    ∃ sg : Sign, ∃ k : Nat,
      ofWord (KernelRun.word ⟨false,s,2*n⟩)*ofWord (KernelRun.word ⟨false,h,2*m⟩) =
        ofWord (KernelRun.word ⟨false,sg,2*k⟩) := by
  change ∃ sg : Sign, ∃ k : Nat, xPower s (2*n)*xPower h (2*m) = xPower sg (2*k)
  by_cases same : h = s
  · subst h
    refine ⟨s,n+m,?_⟩
    rw [show 2*(n+m) = 2*n+2*m by omega,xPower_add]
  have flipped : h = s.flip := by cases s <;> cases h <;> simp_all [Sign.flip]
  subst h
  by_cases le : m ≤ n
  · refine ⟨s,n-m,?_⟩
    rw [xPower_sub_right s (2*n) (2*m) (by omega),show 2*n-2*m = 2*(n-m) by omega]
  · refine ⟨s.flip,m-n,?_⟩
    rw [xPower_sub_left s (2*n) (2*m) (by omega),show 2*m-2*n = 2*(m-n) by omega]

private theorem seed_class (runs : List KernelRun) :
    ofWord (kernelRunsSeed runs) = ofWord (kernelRunsWord runs)*reference :=
  ofWord_append _ _

private theorem cyclic_remove_head (s : Sign) (n m : Nat) (mid rem : List KernelRun)
    (reduce : xPower s n*xPower s.flip m = ofWord (kernelRunsWord rem)) :
    Cyclic (ofWord (kernelRunsSeed (⟨true,s,m⟩::mid++[⟨false,s,n⟩])))
      (ofWord (kernelRunsSeed (mid++rem))) := by
  have move := Cyclic.cycle (yPower s m) ((ofWord (kernelRunsWord mid)*xPower s n)*reference)
  have origin : ofWord (kernelRunsSeed (⟨true,s,m⟩::mid++[⟨false,s,n⟩])) =
      yPower s m*((ofWord (kernelRunsWord mid)*xPower s n)*reference) := by
    rw [seed_class]
    change ofWord (KernelRun.word ⟨true,s,m⟩ ++ kernelRunsWord (mid++[⟨false,s,n⟩])) * reference = _
    rw [kernelRunsWord_append,ofWord_append,ofWord_append]
    simp [kernelRunsWord,mul_assoc]
  have shifted : ((ofWord (kernelRunsWord mid)*xPower s n)*reference)*yPower s m =
      ofWord (kernelRunsSeed (mid++rem)) := by
    have refAction : conjugate reference (yPower s m) = xPower s.flip m :=
      positiveReference_conjugate_secondWord_power s m
    rw [mul_assoc,← conjugate_mul_self reference (yPower s m),refAction,
      mul_assoc,← mul_assoc (xPower s n),reduce,seed_class,kernelRunsWord_append,ofWord_append,mul_assoc]
  rwa [← origin,shifted] at move

private theorem append_first_run (mid : KernelRun) (rest : List KernelRun)
    (alt : Alternating mid rest) (ends : (finalRun mid rest).second = true) (r : KernelRun) (isFirst : r.second = false) :
    Alternating mid (rest++[r]) := by
  induction alt with
  | @last a =>
    have mismatch : a.second ≠ r.second := by
      change a.second = true at ends
      rw [ends,isFirst]
      decide
    exact .next mismatch .last
  | @next a b tail diff _ ih =>
    exact .next diff (ih ends)

private theorem detect_after_cyclic (v : BraidWord 3) (mid : KernelRun) (rest : List KernelRun)
    (start : mid.second = false) (alt : Alternating mid rest) (large : ∀ r ∈ mid::rest, 3 ≤ r.copies)
    (cycle : Cyclic (ofWord v) (ofWord (kernelRunsSeed (mid::rest)))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  have compatible : CompatibleEndpoints mid (finalRun mid rest) := by
    intro position
    exact False.elim (Bool.noConfusion (start.symm.trans position.2))
  intro unit
  have move := signedFullTwist_power_markov_of_cyclic cycle (-2) 5
  exact normalized_fifthPower_not_unitJones_of_three_plus_kernel_runs
    (kernelRunsSeed (mid::rest)) mid rest alt compatible large rfl ((jonesCoefficient_markov move).symm.trans unit)

private theorem detect_after_remainder (v : BraidWord 3) (mid : KernelRun) (rest : List KernelRun)
    (start : mid.second = false) (ends : (finalRun mid rest).second = true)
    (alt : Alternating mid rest) (large : ∀ r ∈ mid::rest, 3 ≤ r.copies)
    (s : Sign) (n : Nat) (positive : 0 < n)
    (cycle : Cyclic (ofWord v) (ofWord (kernelRunsSeed ((mid::rest)++[⟨false,s,n⟩])))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  let r : KernelRun := ⟨false,s,n⟩
  by_cases longRemainder : 3 ≤ n
  · have alternating := append_first_run mid rest alt ends r rfl
    have long : ∀ u ∈ mid::(rest++[r]), 3 ≤ u.copies := by
      intro u mem
      change u ∈ (mid::rest)++[r] at mem
      rcases List.mem_append.mp mem with left | right
      · exact large u left
      · simpa using (show u = r by simpa using right) ▸ longRemainder
    exact detect_after_cyclic v mid (rest++[r]) start alternating long cycle
  · intro unit
    have short : n = 1 ∨ n = 2 := by omega
    have move := signedFullTwist_power_markov_of_cyclic cycle (-2) 5
    exact normalized_fifthPower_not_unitJones_of_short_final_run
      (kernelRunsSeed ((mid::rest)++[r])) mid rest s n alt start ends large short rfl
      ((jonesCoefficient_markov move).symm.trans unit)

/-- An initial second-generator run and a final first-generator run of
the same sign combine. A long alternating middle excludes unit Jones
for every size of the terminal remainder. -/
theorem normalized_fifthPower_not_unitJones_of_sameSign_terminal_runs
    (v : BraidWord 3) (s : Sign) (m n : Nat) (mid : KernelRun) (rest : List KernelRun)
    (start : mid.second = false) (ends : (finalRun mid rest).second = true)
    (alt : Alternating mid rest) (large : ∀ r ∈ mid::rest, 3 ≤ r.copies)
    (factor : ofWord v = ofWord (kernelRunsSeed (⟨true,s,m⟩::(mid::rest)++[⟨false,s,n⟩]))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  by_cases equal : n = m
  · subst m
    have cycle := cyclic_remove_head s n n (mid::rest) [] (xPower_flip_cancel s n)
    rw [← factor,List.append_nil] at cycle
    exact detect_after_cyclic v mid rest start alt large cycle
  by_cases larger : m < n
  · let r : KernelRun := ⟨false,s,n-m⟩
    have reduced : xPower s n*xPower s.flip m = ofWord (kernelRunsWord [r]) := by
      rw [xPower_sub_right s n m (by omega)]
      simp [kernelRunsWord,r]
    have cycle := cyclic_remove_head s n m (mid::rest) [r] reduced
    rw [← factor] at cycle
    exact detect_after_remainder v mid rest start ends alt large s (n-m) (by omega) cycle
  · let r : KernelRun := ⟨false,s.flip,m-n⟩
    have reduced : xPower s n*xPower s.flip m = ofWord (kernelRunsWord [r]) := by
      rw [xPower_sub_left s n m (by omega)]
      simp [kernelRunsWord,r]
    have cycle := cyclic_remove_head s n m (mid::rest) [r] reduced
    rw [← factor] at cycle
    exact detect_after_remainder v mid rest start ends alt large s.flip (m-n) (by omega) cycle

/-- The same-sign terminal reduction applies to the mirrored factor at
the negative reference. -/
theorem normalized_fifthPower_not_unitJones_of_mirrored_sameSign_terminal_runs
    (v : BraidWord 3) (s : Sign) (m n : Nat) (mid : KernelRun) (rest : List KernelRun)
    (start : mid.second = false) (ends : (finalRun mid rest).second = true)
    (alt : Alternating mid rest) (large : ∀ r ∈ mid::rest, 3 ≤ r.copies)
    (factor : ofWord (v.map Crossing.mirror) =
      ofWord (kernelRunsSeed (⟨true,s,m⟩::(mid::rest)++[⟨false,s,n⟩]))) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  exact normalized_fifthPower_not_unitJones_of_sameSign_terminal_runs (v.map Crossing.mirror)
    s m n mid rest start ends alt large factor (normalized_fifthPower_mirror_unit v unit)

theorem normalized_fifthPower_not_unitJones_of_sameSign_end_runs
    (v : BraidWord 3) (s : Sign) (m n : Nat) (mid : KernelRun) (rest : List KernelRun)
    (start : mid.second = false) (ends : (finalRun mid rest).second = true)
    (alt : Alternating mid rest) (large : ∀ r ∈ mid::rest, 3 ≤ r.copies)
    (_difference : n = m ∨ m+3 ≤ n ∨ n+3 ≤ m)
    (factor : ofWord v = ofWord (kernelRunsSeed (⟨true,s,m⟩::(mid::rest)++[⟨false,s,n⟩]))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_sameSign_terminal_runs v s m n mid rest start ends alt large factor

theorem normalized_fifthPower_not_unitJones_of_mirrored_sameSign_end_runs
    (v : BraidWord 3) (s : Sign) (m n : Nat) (mid : KernelRun) (rest : List KernelRun)
    (start : mid.second = false) (ends : (finalRun mid rest).second = true)
    (alt : Alternating mid rest) (large : ∀ r ∈ mid::rest, 3 ≤ r.copies)
    (_difference : n = m ∨ m+3 ≤ n ∨ n+3 ≤ m)
    (factor : ofWord (v.map Crossing.mirror) =
      ofWord (kernelRunsSeed (⟨true,s,m⟩::(mid::rest)++[⟨false,s,n⟩]))) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_mirrored_sameSign_terminal_runs v s m n mid rest start ends alt large factor

private theorem split_final_run (r : KernelRun) (rest : List KernelRun) (alt : Alternating r rest)
    (nonempty : rest ≠ []) : ∃ middle last, rest = middle++[last] ∧
      Alternating r middle ∧ (finalRun r middle).second ≠ last.second := by
  induction alt with
  | last => exact False.elim (nonempty rfl)
  | @next r s rest diff tailAlt ih =>
    cases rest with
    | nil => exact ⟨[],s,rfl,.last,diff⟩
    | cons t rest =>
      obtain ⟨middle,last,eq,alternating,ends⟩ := ih (by simp)
      exact ⟨s::middle,last,congrArg (s::·) eq,.next diff alternating,ends⟩

private theorem finalRun_append_single (r last : KernelRun) (middle : List KernelRun) :
    finalRun r (middle++[last]) = last := by
  induction middle generalizing r with
  | nil => rfl
  | cons s middle ih => exact ih s

private theorem run_record (r : KernelRun) (b : Bool) (s : Sign) (side : r.second = b) (sign : r.sign = s) :
    r = ⟨b,s,r.copies⟩ := by
  cases r
  simp_all

/-- With at least three alternating runs and three copies in each run,
the normalized fifth power cannot have unit Jones, for every endpoint
orientation and every sign pattern. -/
theorem normalized_fifthPower_not_unitJones_of_alternating_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (count : 3 ≤ (first::rest).length) (large : ∀ r ∈ first::rest, 3 ≤ r.copies)
    (factor : ofWord v = ofWord (kernelRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  by_cases compatible : CompatibleEndpoints first (finalRun first rest)
  · exact normalized_fifthPower_not_unitJones_of_three_plus_kernel_runs v first rest alt compatible large factor
  cases rest with
  | nil => simp at count
  | cons mid rest =>
    have nonempty : rest ≠ [] := by intro nil; simp [nil] at count
    cases alt with
    | next differs inner =>
      obtain ⟨middle,last,runs,alternating,finalDiffers⟩ := split_final_run mid rest inner nonempty
      subst rest
      change ¬ CompatibleEndpoints first (finalRun mid (middle++[last])) at compatible
      rw [finalRun_append_single] at compatible
      have exceptional : last.second = false ∧ first.second = true := by
        by_cases position : last.second = false ∧ first.second = true
        · exact position
        · exact False.elim (compatible (fun h => False.elim (position h)))
      have same : last.sign = first.sign := by
        by_cases equal : last.sign = first.sign
        · exact equal
        · exact False.elim (compatible (fun _ => equal))
      have firstMid : mid.second = false := by
        rw [exceptional.2] at differs
        cases h : mid.second <;> simp_all
      have lastMid : (finalRun mid middle).second = true := by
        rw [exceptional.1] at finalDiffers
        cases h : (finalRun mid middle).second <;> simp_all
      have innerLarge : ∀ r ∈ mid::middle, 3 ≤ r.copies := by
        intro r mem
        exact large r (List.mem_cons_of_mem _ (List.mem_append_left [last] mem))
      have headRecord := run_record first true first.sign exceptional.2 rfl
      have lastRecord := run_record last false first.sign exceptional.1 same
      rw [headRecord,lastRecord] at factor
      exact normalized_fifthPower_not_unitJones_of_sameSign_terminal_runs
        v first.sign first.copies last.copies mid middle firstMid lastMid alternating innerLarge factor

/-- The unrestricted endpoint argument also applies to the mirrored
factor at the negative reference. -/
theorem normalized_fifthPower_not_unitJones_of_mirrored_alternating_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (count : 3 ≤ (first::rest).length) (large : ∀ r ∈ first::rest, 3 ≤ r.copies)
    (factor : ofWord (v.map Crossing.mirror) = ofWord (kernelRunsSeed (first::rest))) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  exact normalized_fifthPower_not_unitJones_of_alternating_kernel_runs (v.map Crossing.mirror)
    first rest alt count large factor (normalized_fifthPower_mirror_unit v unit)

/-- Alternating factors with at least three copies in every run give
unknot closure whenever the normalized fifth power has unit Jones. -/
theorem normalized_fifthPower_isUnknot_of_alternating_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (large : ∀ r ∈ first::rest, 3 ≤ r.copies)
    (factor : ofWord v = ofWord (kernelRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  cases rest with
  | nil =>
    obtain ⟨second,s,n⟩ := first
    cases second
    · apply normalized_fifthPower_isUnknot_of_first_kernel_power v s n ?_ unit
      simpa [kernelRunsSeed,kernelRunsWord,KernelRun.word,kernelWord] using factor
    · apply normalized_fifthPower_isUnknot_of_second_kernel_power v s n ?_ unit
      simpa [kernelRunsSeed,kernelRunsWord,KernelRun.word,kernelWord] using factor
  | cons next rest =>
    cases rest with
    | nil =>
      have differs : first.second ≠ next.second := by cases alt with | next h _ => exact h
      obtain ⟨side,s,n⟩ := first
      obtain ⟨other,h,m⟩ := next
      cases side <;> cases other
      · exact False.elim (differs rfl)
      · apply normalized_fifthPower_isUnknot_of_twoRun_kernel_factor v s h n m ?_ unit
        simpa [kernelRunsSeed,kernelRunsWord,KernelRun.word,kernelWord,twoRunKernelSeed,List.append_assoc] using factor
      · apply normalized_fifthPower_isUnknot_of_reverse_twoRun_kernel_factor v h s m n ?_ unit
        simpa [kernelRunsSeed,kernelRunsWord,KernelRun.word,kernelWord,mul_assoc] using factor
      · exact False.elim (differs rfl)
    | cons third rest =>
      exact False.elim (normalized_fifthPower_not_unitJones_of_alternating_kernel_runs
        v first (next::third::rest) alt (by simp) large factor unit)

/-- The alternating-run detection theorem transfers to the negative
reference with its mirrored kernel generators. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_alternating_kernel_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (large : ∀ r ∈ first::rest, 3 ≤ r.copies)
    (factor : ofWord (v.map Crossing.mirror) = ofWord (kernelRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro target targetUnit
  exact normalized_fifthPower_isUnknot_of_alternating_kernel_runs (v.map Crossing.mirror)
    first rest alt large factor targetUnit

end Jones.TL₄.FoldKernelTransfer
