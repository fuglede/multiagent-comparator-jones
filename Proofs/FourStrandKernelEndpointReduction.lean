import Proofs.FourStrandLongKernelRuns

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

private theorem kernelRunsWord_append (u v : List KernelRun) :
    kernelRunsWord (u++v) = kernelRunsWord u++kernelRunsWord v := by
  induction u with
  | nil => rfl
  | cons r u ih => rw [List.cons_append,kernelRunsWord,ih,kernelRunsWord,List.append_assoc]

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
    (r : KernelRun) (isFirst : r.second = false) (longRemainder : 3 ≤ r.copies)
    (cycle : Cyclic (ofWord v) (ofWord (kernelRunsSeed ((mid::rest)++[r])))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  have alternating := append_first_run mid rest alt ends r isFirst
  have long : ∀ u ∈ mid::(rest++[r]), 3 ≤ u.copies := by
    intro u mem
    change u ∈ (mid::rest)++[r] at mem
    rcases List.mem_append.mp mem with left | right
    · exact large u left
    · simpa using (show u = r by simpa using right) ▸ longRemainder
  exact detect_after_cyclic v mid (rest++[r]) start alternating long cycle

/-- An initial second-generator run and a final first-generator run of
the same sign can be combined. If they cancel or leave at least three
copies, a long alternating middle still excludes unit Jones. -/
theorem normalized_fifthPower_not_unitJones_of_sameSign_end_runs
    (v : BraidWord 3) (s : Sign) (m n : Nat) (mid : KernelRun) (rest : List KernelRun)
    (start : mid.second = false) (ends : (finalRun mid rest).second = true)
    (alt : Alternating mid rest) (large : ∀ r ∈ mid::rest, 3 ≤ r.copies)
    (difference : n = m ∨ m+3 ≤ n ∨ n+3 ≤ m)
    (factor : ofWord v = ofWord (kernelRunsSeed (⟨true,s,m⟩::(mid::rest)++[⟨false,s,n⟩]))) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  rcases difference with rfl | larger | larger
  · have cycle := cyclic_remove_head s n n (mid::rest) [] (xPower_flip_cancel s n)
    rw [← factor,List.append_nil] at cycle
    exact detect_after_cyclic v mid rest start alt large cycle
  · let r : KernelRun := ⟨false,s,n-m⟩
    have reduced : xPower s n*xPower s.flip m = ofWord (kernelRunsWord [r]) := by
      rw [xPower_sub_right s n m (by omega)]
      simp [kernelRunsWord,r]
    have cycle := cyclic_remove_head s n m (mid::rest) [r] reduced
    rw [← factor] at cycle
    exact detect_after_remainder v mid rest start ends alt large r rfl (by dsimp [r]; omega) cycle
  · let r : KernelRun := ⟨false,s.flip,m-n⟩
    have reduced : xPower s n*xPower s.flip m = ofWord (kernelRunsWord [r]) := by
      rw [xPower_sub_left s n m (by omega)]
      simp [kernelRunsWord,r]
    have cycle := cyclic_remove_head s n m (mid::rest) [r] reduced
    rw [← factor] at cycle
    exact detect_after_remainder v mid rest start ends alt large r rfl (by dsimp [r]; omega) cycle

/-- The same-sign endpoint reduction also applies to the mirrored
factor at the negative reference. -/
theorem normalized_fifthPower_not_unitJones_of_mirrored_sameSign_end_runs
    (v : BraidWord 3) (s : Sign) (m n : Nat) (mid : KernelRun) (rest : List KernelRun)
    (start : mid.second = false) (ends : (finalRun mid rest).second = true)
    (alt : Alternating mid rest) (large : ∀ r ∈ mid::rest, 3 ≤ r.copies)
    (difference : n = m ∨ m+3 ≤ n ∨ n+3 ≤ m)
    (factor : ofWord (v.map Crossing.mirror) =
      ofWord (kernelRunsSeed (⟨true,s,m⟩::(mid::rest)++[⟨false,s,n⟩]))) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  exact normalized_fifthPower_not_unitJones_of_sameSign_end_runs (v.map Crossing.mirror)
    s m n mid rest start ends alt large difference factor (normalized_fifthPower_mirror_unit v unit)

end Jones.TL₄.FoldKernelTransfer
