import Proofs.FourStrandSquaredFourRunsDerivative
import Proofs.FourStrandKernelEndpointReduction

/-!
# Exclusion of four forward squared runs

The second derivative at minus one forces the outer powers to agree.
The long-run obstruction and the remaining moment equations then leave
four candidates, each excluded by its exact Burau trace at two.
-/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind SparseLaurent

private def runAt (side : Bool) (n : Int) : KernelRun :=
  ⟨side,if n < 0 then .negative else .positive,n.natAbs⟩

private def fourRunsAt (a b c d : Int) : List KernelRun :=
  [runAt false a,runAt true b,runAt false c,runAt true d]

private theorem runAt_signed (r : KernelRun) (positive : 0 < r.copies) :
    runAt r.second r.signedCopies = r := by
  obtain ⟨side,s,n⟩ := r
  change 0 < n at positive
  cases s <;> simp [runAt,KernelRun.signedCopies,Sign.exponent, Nat.ne_of_gt positive]

private theorem signedCopies_of_one (r : KernelRun) (h : r.copies = 1) :
    r.signedCopies = 1 ∨ r.signedCopies = -1 := by
  cases hs : r.sign <;> simp [KernelRun.signedCopies,h,hs,Sign.exponent]

private theorem short_candidates (a b c d : Int) (outer : a = d) (sum : b+c+d = 0)
    (difference : (a+c)-(b+d) = 0 ∨ (a+c)-(b+d) = 1)
    (bn : b ≠ 0) (cn : c ≠ 0)
    (short : (a = 1 ∨ a = -1) ∨ (b = 1 ∨ b = -1) ∨ (c = 1 ∨ c = -1) ∨ (d = 1 ∨ d = -1)) :
    (a,b,c,d) = (-2,1,1,-2) ∨ (a,b,c,d) = (2,-1,-1,2) ∨
    (a,b,c,d) = (3,-2,-1,3) ∨ (a,b,c,d) = (-3,1,2,-3) := by
  subst d
  have small : (a = 1 ∨ a = -1) ∨ (b = 1 ∨ b = -1) ∨ (c = 1 ∨ c = -1) := by
    rcases short with aSmall | bSmall | cSmall | aSmall
    · exact .inl aSmall
    · exact .inr (.inl bSmall)
    · exact .inr (.inr cSmall)
    · exact .inl aSmall
  rcases small with (h | h) | (h | h) | h | h <;>
    rcases difference with e | e <;> simp only [Prod.mk.injEq] <;> omega

private theorem large_forward_excluded
    (v : BraidWord 3) (a b c d : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false) (hd : d.second = true)
    (large : 2 ≤ a.copies ∧ 2 ≤ b.copies ∧ 2 ≤ c.copies ∧ 2 ≤ d.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  rw [squaredRunsSeed_eq_kernelRunsSeed] at factor
  let a' : KernelRun := {a with copies := 2*a.copies}
  let b' : KernelRun := {b with copies := 2*b.copies}
  let c' : KernelRun := {c with copies := 2*c.copies}
  let d' : KernelRun := {d with copies := 2*d.copies}
  change ArtinWord.ofWord v = ArtinWord.ofWord (kernelRunsSeed [a',b',c',d']) at factor
  apply normalized_fifthPower_not_unitJones_of_alternating_kernel_runs v a' [b',c',d'] ?_ (by change 3 ≤ 4; decide) ?_ factor
  · exact .next (by simp [a',b',ha,hb]) (.next (by simp [b',c',hb,hc]) (.next (by simp [c',d',hc,hd]) .last))
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · change 3 ≤ 2*a.copies
      omega
    · change 3 ≤ 2*b.copies
      omega
    · change 3 ≤ 2*c.copies
      omega
    · change 3 ≤ 2*d.copies
      omega

private theorem classify_short_forward
    (v : BraidWord 3) (a b c d : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false) (hd : d.second = true)
    (apos : 0 < a.copies) (bpos : 0 < b.copies) (cpos : 0 < c.copies) (dpos : 0 < d.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    [a,b,c,d] = fourRunsAt (-2) 1 1 (-2) ∨ [a,b,c,d] = fourRunsAt 2 (-1) (-1) 2 ∨
    [a,b,c,d] = fourRunsAt 3 (-2) (-1) 3 ∨ [a,b,c,d] = fourRunsAt (-3) 1 2 (-3) := by
  by_cases large : 2 ≤ a.copies ∧ 2 ≤ b.copies ∧ 2 ≤ c.copies ∧ 2 ≤ d.copies
  · exact False.elim (large_forward_excluded v a b c d ha hb hc hd large factor unit)
  have one : a.copies = 1 ∨ b.copies = 1 ∨ c.copies = 1 ∨ d.copies = 1 := by omega
  have small := one.imp (signedCopies_of_one a) (fun h =>
    h.imp (signedCopies_of_one b) (fun h => h.imp (signedCopies_of_one c) (signedCopies_of_one d)))
  obtain ⟨area,difference⟩ := squared_forward_four_run_moments v a b c d ha hb hc hd factor unit
  have outer := squared_forward_four_run_equal_end_exponents v a b c d ha hb hc hd bpos cpos factor unit
  have zero : a.signedCopies * (b.signedCopies + c.signedCopies + d.signedCopies) = 0 := by
    rw [← outer] at area ⊢
    grind only
  have an := a.signedCopies_ne_zero apos
  have sum := (Int.mul_eq_zero.mp zero).resolve_left an
  have h := short_candidates _ _ _ _ outer sum difference
    (b.signedCopies_ne_zero bpos) (c.signedCopies_ne_zero cpos) small
  have runs : fourRunsAt a.signedCopies b.signedCopies c.signedCopies d.signedCopies = [a,b,c,d] := by
    unfold fourRunsAt
    have first := (congrArg (fun side => runAt side a.signedCopies) ha).symm.trans (runAt_signed a apos)
    have second := (congrArg (fun side => runAt side b.signedCopies) hb).symm.trans (runAt_signed b bpos)
    have third := (congrArg (fun side => runAt side c.signedCopies) hc).symm.trans (runAt_signed c cpos)
    have fourth := (congrArg (fun side => runAt side d.signedCopies) hd).symm.trans (runAt_signed d dpos)
    rw [first,second,third,fourth]
  let restore := fun (e : Int × Int × Int × Int) => fourRunsAt e.1 e.2.1 e.2.2.1 e.2.2.2
  rw [← runs]
  exact h.imp (congrArg restore) (fun h => h.imp (congrArg restore) (fun h => h.imp (congrArg restore) (congrArg restore)))

private def columnEntry (v : Rat × Rat × Rat) (j : Fin 3) : Rat :=
  if j = 0 then v.1 else if j = 1 then v.2.1 else v.2.2

private def columnAtTwo (w : BraidWord 3) (v : Rat × Rat × Rat) : Rat × Rat × Rat :=
  match w with
  | [] => v
  | g :: rest =>
    let previous := columnAtTwo rest v
    let step := burauGenerator 2 (1/2) g (columnEntry previous)
    (step 0,step 1,step 2)

private theorem columnAtTwo_eq (w : BraidWord 3) (v : Rat × Rat × Rat) :
    columnEntry (columnAtTwo w v) = burauWord 2 (1/2) w (columnEntry v) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [burauWord,← ih]
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> rfl

private def traceAtTwo (w : BraidWord 3) : Rat :=
  (columnAtTwo w (1,0,0)).1+(columnAtTwo w (0,1,0)).2.1+(columnAtTwo w (0,0,1)).2.2

private theorem evaluate_two_eq (w : BraidWord 3) :
    evaluate 2 (standardTracePolynomial w) = traceAtTwo w := by
  rw [evaluate_standardTracePolynomial 2 (by decide +kernel),show (2:Rat)⁻¹ = 1/2 by decide +kernel]
  have basis0 : supported (0:Fin 3) (1:Rat) = columnEntry (1,0,0) := by
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> rfl
  have basis1 : supported (1:Fin 3) (1:Rat) = columnEntry (0,1,0) := by
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> rfl
  have basis2 : supported (2:Fin 3) (1:Rat) = columnEntry (0,0,1) := by
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> rfl
  rw [standardBurauTrace,basis0,basis1,basis2]
  change burauWord 2 (1/2) w (columnEntry (1,0,0)) 0 +
    burauWord 2 (1/2) w (columnEntry (0,1,0)) 1 + burauWord 2 (1/2) w (columnEntry (0,0,1)) 2 = _
  simp only [← columnAtTwo_eq, traceAtTwo]
  rfl

private theorem short_candidate_trace_ne (runs : List KernelRun)
    (listed : runs = fourRunsAt (-2) 1 1 (-2) ∨ runs = fourRunsAt 2 (-1) (-1) 2 ∨
      runs = fourRunsAt 3 (-2) (-1) 3 ∨ runs = fourRunsAt (-3) 1 2 (-3)) :
    traceAtTwo (squaredRunsSeed runs) ≠ -4 := by
  rcases listed with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Four nonempty alternating squared runs in first-second-first-second
order cannot give unit Jones after taking the normalized fifth power. -/
theorem normalized_fifthPower_not_unitJones_of_squared_forward_four_runs
    (v : BraidWord 3) (a b c d : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false) (hd : d.second = true)
    (apos : 0 < a.copies) (bpos : 0 < b.copies) (cpos : 0 < c.copies) (dpos : 0 < d.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have candidate := classify_short_forward v a b c d ha hb hc hd apos bpos cpos dpos factor unit
  have traceEq : coefficient (standardTracePolynomial (squaredRunsSeed [a,b,c,d])) = coefficient [(2,-1)] :=
    squaredKernel_standardTrace_of_unitJones v (kernelRunLetters [a,b,c,d]) factor unit
  have atTwo := evaluate_congr 2 (congrFun traceEq)
  rw [evaluate_two_eq, show evaluate 2 [(2,-1)] = -4 by decide +kernel] at atTwo
  exact short_candidate_trace_ne _ candidate atTwo

/-- The forward four-run obstruction transfers to the negative reference. -/
theorem normalized_fifthPower_not_unitJones_of_mirrored_squared_forward_four_runs
    (v : BraidWord 3) (a b c d : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false) (hd : d.second = true)
    (apos : 0 < a.copies) (bpos : 0 < b.copies) (cpos : 0 < c.copies) (dpos : 0 < d.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d])) :
    jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  exact normalized_fifthPower_not_unitJones_of_squared_forward_four_runs (v.map Crossing.mirror)
    a b c d ha hb hc hd apos bpos cpos dpos factor (normalized_fifthPower_mirror_unit v unit)

private theorem isUnknot_of_fixed_run_signs
    (v : BraidWord 3) (runs : List KernelRun) (s h : Sign)
    (fixed : ∀ r ∈ runs, r.sign = if r.second then h else s)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed runs))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_squared_fixed_signs v (kernelRunLetters runs) s h ?_ factor unit
  intro g member
  obtain ⟨r, hr, hg⟩ := List.mem_flatMap.mp member
  rw [List.eq_of_mem_replicate hg]
  exact fixed r hr

/-- The normalized fifth power detects the unknot on squared-generator
factors with at most four alternating nonempty runs. -/
theorem normalized_fifthPower_isUnknot_of_squared_at_most_four_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (count : (first::rest).length ≤ 4) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  cases rest with
  | nil =>
    apply isUnknot_of_fixed_run_signs v [first] first.sign first.sign ?_ factor unit
    simp
  | cons second rest =>
    cases alt with
    | next differs tail =>
      cases rest with
      | nil =>
        cases ha : first.second <;> cases hb : second.second
        · exact False.elim (differs (ha.trans hb.symm))
        · exact isUnknot_of_fixed_run_signs v [first,second] first.sign second.sign (by simp [ha,hb]) factor unit
        · exact isUnknot_of_fixed_run_signs v [first,second] second.sign first.sign (by simp [ha,hb]) factor unit
        · exact False.elim (differs (ha.trans hb.symm))
      | cons third rest =>
        cases tail with
        | next inner tail =>
          cases rest with
          | nil =>
            exact False.elim (normalized_fifthPower_not_unitJones_of_squared_three_runs v first second third differs inner
              (positive first (by simp)) (positive second (by simp)) (positive third (by simp)) factor unit)
          | cons fourth rest =>
            cases rest with
            | cons extra rest => simp at count
            | nil =>
              cases tail with
              | next final _ =>
                have firstPos := positive first (by simp)
                have secondPos := positive second (by simp)
                have thirdPos := positive third (by simp)
                have fourthPos := positive fourth (by simp)
                exfalso
                cases ha : first.second <;> cases hb : second.second <;> cases hc : third.second <;>
                  cases hd : fourth.second <;>
                  first
                  | exact differs (ha.trans hb.symm)
                  | exact inner (hb.trans hc.symm)
                  | exact final (hc.trans hd.symm)
                  | exact normalized_fifthPower_not_unitJones_of_squared_forward_four_runs
                      v first second third fourth ha hb hc hd firstPos secondPos thirdPos fourthPos factor unit
                  | exact normalized_fifthPower_not_unitJones_of_squared_reverse_four_runs
                      v first second third fourth ha hb hc hd secondPos thirdPos factor unit

/-- The same detection statement holds for negative reference seeds. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_squared_at_most_four_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (count : (first::rest).length ≤ 4) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro _ mirroredUnit
  exact normalized_fifthPower_isUnknot_of_squared_at_most_four_runs (v.map Crossing.mirror)
    first rest alt count positive factor mirroredUnit

end Jones.TL₄.FoldKernelTransfer
