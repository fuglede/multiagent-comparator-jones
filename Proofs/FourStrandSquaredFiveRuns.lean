import Proofs.FourStrandSquaredFourRuns

/-!
# Detection for up to five alternating squared runs

Cycling an initial power of the second generator through the positive
reference turns it into the opposite power of the first generator.
This brings five-run seeds of either orientation under the derivative
obstruction for the first-second-first-second-first order.
-/

namespace Jones.TL₄.FoldKernelTransfer

open ArtinWord (ofWord ofWord_append Cyclic conjugate_mul_self mul_assoc)

/-- Cycling the initial second-generator run through the reference gives a
first-generator suffix with the opposite exponent. -/
theorem squaredRunsSeed_cycle_second (s : Sign) (n : Nat) (rest : List KernelRun) :
    Cyclic (ofWord (squaredRunsSeed (⟨true,s,n⟩::rest)))
      (ofWord (squaredRunsSeed (rest++[⟨false,s.flip,n⟩]))) := by
  let restWord := kernelRunsWord (rest.map fun r => {r with copies := 2*r.copies})
  let first := ofWord (KernelRun.word ⟨true,s,2*n⟩)
  let last := ofWord (KernelRun.word ⟨false,s.flip,2*n⟩)
  let reference := ofWord (fifthPowerReferenceSeed .positive)
  have origin : ofWord (squaredRunsSeed (⟨true,s,n⟩::rest)) = first*(ofWord restWord*reference) := by
    rw [squaredRunsSeed_eq_kernelRunsSeed]
    change ofWord ((KernelRun.word ⟨true,s,2*n⟩ ++ restWord) ++ fifthPowerReferenceSeed .positive) = _
    simp [ofWord_append,first,reference]
  have shifted : ofWord (squaredRunsSeed (rest++[⟨false,s.flip,n⟩])) = (ofWord restWord*last)*reference := by
    rw [squaredRunsSeed_eq_kernelRunsSeed,kernelRunsSeed,List.map_append,kernelRunsWord_append,ofWord_append,ofWord_append]
    simp [kernelRunsWord,last,reference,restWord]
  have conjugated : ArtinWord.conjugate reference first = last :=
    positiveReference_conjugate_secondWord_power s (2*n)
  rw [origin,shifted,mul_assoc,← conjugated,conjugate_mul_self,← mul_assoc (ofWord restWord)]
  exact Cyclic.cycle first (ofWord restWord*reference)

/-- After cycling a second-generator prefix, any first-generator suffix
can absorb the inverse of that prefix in square units. -/
theorem squaredRunsSeed_cycle_second_merge (s h : Sign) (n m : Nat) (rest : List KernelRun) :
    ∃ sg : Sign, ∃ k : Nat,
      Cyclic (ofWord (squaredRunsSeed (⟨true,s,n⟩::rest++[⟨false,h,m⟩])))
        (ofWord (squaredRunsSeed (rest++[⟨false,sg,k⟩]))) := by
  obtain ⟨sg,k,merged⟩ := doubled_firstRun_merge h s.flip m n
  refine ⟨sg,k,?_⟩
  have cycle := squaredRunsSeed_cycle_second s n (rest++[⟨false,h,m⟩])
  have same : ofWord (squaredRunsSeed ((rest++[⟨false,h,m⟩])++[⟨false,s.flip,n⟩])) =
      ofWord (squaredRunsSeed (rest++[⟨false,sg,k⟩])) := by
    simp only [squaredRunsSeed_eq_kernelRunsSeed,kernelRunsSeed,List.map_append,kernelRunsWord_append,
      ofWord_append,List.map_cons,List.map_nil,kernelRunsWord,List.append_nil]
    simp only [mul_assoc]
    rw [← mul_assoc (ofWord (KernelRun.word ⟨false,h,2*m⟩)),merged]
  exact same ▸ cycle

/-- The other order of five alternating squared runs is also excluded. -/
theorem normalized_fifthPower_not_unitJones_of_squared_reverse_five_runs
    (v : BraidWord 3) (a b c d e : KernelRun)
    (ha : a.second = true) (hb : b.second = false) (hc : c.second = true)
    (hd : d.second = false) (he : e.second = true)
    (bpos : 0 < b.copies) (cpos : 0 < c.copies) (dpos : 0 < d.copies)
    (factor : ofWord v = ofWord (squaredRunsSeed [a,b,c,d,e])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have front : a = ⟨true,a.sign,a.copies⟩ := by cases a; simp_all
  let tail : KernelRun := ⟨false,a.sign.flip,a.copies⟩
  let seed := squaredRunsSeed [b,c,d,e,tail]
  have source := factor.trans (congrArg (fun r => ofWord (squaredRunsSeed [r,b,c,d,e])) front)
  have cycle : Cyclic (ofWord v) (ofWord seed) :=
    source ▸ squaredRunsSeed_cycle_second a.sign a.copies [b,c,d,e]
  have moved := (jonesCoefficient_markov (signedFullTwist_power_markov_of_cyclic cycle (-2) 5)).symm.trans unit
  exact normalized_fifthPower_not_unitJones_of_squared_forward_five_runs seed b c d e tail
    hb hc hd he rfl bpos cpos dpos rfl moved

/-- Six alternating squared runs beginning with the second generator
cycle to at most five runs and cannot give unit Jones. -/
theorem normalized_fifthPower_not_unitJones_of_squared_reverse_six_runs
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = true) (hb : b.second = false) (hc : c.second = true)
    (hd : d.second = false) (he : e.second = true) (hf : f.second = false)
    (bpos : 0 < b.copies) (cpos : 0 < c.copies) (dpos : 0 < d.copies)
    (factor : ofWord v = ofWord (squaredRunsSeed [a,b,c,d,e,f])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have front : a = ⟨true,a.sign,a.copies⟩ := by cases a; simp_all
  have back : f = ⟨false,f.sign,f.copies⟩ := by
    obtain ⟨side,sign,copies⟩ := f
    change side = false at hf
    subst side
    rfl
  obtain ⟨sg,k,cycle⟩ := squaredRunsSeed_cycle_second_merge a.sign f.sign a.copies f.copies [b,c,d,e]
  let tail : KernelRun := ⟨false,sg,k⟩
  let seed := squaredRunsSeed [b,c,d,e,tail]
  have ends : (a,f) = (⟨true,a.sign,a.copies⟩,⟨false,f.sign,f.copies⟩) := Prod.ext front back
  have source := factor.trans (congrArg (fun pair : KernelRun × KernelRun =>
    ofWord (squaredRunsSeed [pair.1,b,c,d,e,pair.2])) ends)
  have rotated : Cyclic (ofWord v) (ofWord seed) := source ▸ cycle
  have moved := (jonesCoefficient_markov (signedFullTwist_power_markov_of_cyclic rotated (-2) 5)).symm.trans unit
  exact normalized_fifthPower_not_unitJones_of_squared_forward_five_runs seed b c d e tail
    hb hc hd he rfl bpos cpos dpos rfl moved

/-- The reverse six-run obstruction also holds for the mirrored seed. -/
theorem normalized_fifthPower_not_unitJones_of_mirrored_squared_reverse_six_runs
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = true) (hb : b.second = false) (hc : c.second = true)
    (hd : d.second = false) (he : e.second = true) (hf : f.second = false)
    (bpos : 0 < b.copies) (cpos : 0 < c.copies) (dpos : 0 < d.copies)
    (factor : ofWord (v.map Crossing.mirror) = ofWord (squaredRunsSeed [a,b,c,d,e,f])) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  exact normalized_fifthPower_not_unitJones_of_squared_reverse_six_runs (v.map Crossing.mirror)
    a b c d e f ha hb hc hd he hf bpos cpos dpos factor (normalized_fifthPower_mirror_unit v unit)

private theorem five_alternating_squared_runs_excluded
    (v : BraidWord 3) (a b c d e : KernelRun) (alt : Alternating a [b,c,d,e])
    (positive : ∀ r ∈ [a,b,c,d,e], 0 < r.copies)
    (factor : ofWord v = ofWord (squaredRunsSeed [a,b,c,d,e])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  cases alt with
  | next ab alt =>
    cases alt with
    | next bc alt =>
      cases alt with
      | next cd alt =>
        cases alt with
        | next de _ =>
          cases ha : a.second <;> cases hb : b.second <;> cases hc : c.second <;>
            cases hd : d.second <;> cases he : e.second <;>
            first
            | exact False.elim (ab (ha.trans hb.symm))
            | exact False.elim (bc (hb.trans hc.symm))
            | exact False.elim (cd (hc.trans hd.symm))
            | exact False.elim (de (hd.trans he.symm))
            | exact normalized_fifthPower_not_unitJones_of_squared_forward_five_runs v a b c d e
                ha hb hc hd he (positive a (by simp)) (positive b (by simp)) (positive c (by simp)) factor
            | exact normalized_fifthPower_not_unitJones_of_squared_reverse_five_runs v a b c d e
                ha hb hc hd he (positive b (by simp)) (positive c (by simp)) (positive d (by simp)) factor

/-- The normalized fifth power detects the unknot for squared-generator
factors with one to five alternating nonempty runs. -/
theorem normalized_fifthPower_isUnknot_of_squared_at_most_five_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (count : (first::rest).length ≤ 5) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (factor : ofWord v = ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  by_cases small : (first::rest).length ≤ 4
  · exact normalized_fifthPower_isUnknot_of_squared_at_most_four_runs v first rest alt small positive factor unit
  have length : rest.length = 4 := by simp at count small; omega
  obtain _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩ := rest
  all_goals simp at length
  subst tail
  exact False.elim (five_alternating_squared_runs_excluded v first b c d e alt positive factor unit)

/-- The five-run detection theorem transfers to the negative reference. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_squared_at_most_five_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (count : (first::rest).length ≤ 5) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (factor : ofWord (v.map Crossing.mirror) = ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro _ mirroredUnit
  exact normalized_fifthPower_isUnknot_of_squared_at_most_five_runs (v.map Crossing.mirror)
    first rest alt count positive factor mirroredUnit

end Jones.TL₄.FoldKernelTransfer
