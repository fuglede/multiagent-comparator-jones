import Proofs.FourStrandSquaredSevenFiveLongFirstFourthZeroSumDetection
import Proofs.FourStrandSquaredSevenFiveLongFirstFourthSumTwoTrace

/-! Exclusion of the first-fourth single-square positions and their reflection. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- The first-fourth single-square positions exclude unit Jones when
the other five runs have at least three squares. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fourth
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 3 then r.copies = 1 else 3 ≤ r.copies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let s := a.signedCopies
  let x := s+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let E := s*x-2
  let B := s*b.signedCopies
  let C := s*c.signedCopies
  let F := s*f.signedCopies
  let Z := if s=1 then z else 1-z
  have short : s=1 ∨ s= -1 := a.signedCopies_of_single_square (bounds 0)
  have sumTwo := squared_first_seven_unitJones_fiveLong_first_fourth_sum_two
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have eZero : E=0 := by dsimp only [E,x,s]; omega
  have same := squared_first_seven_unitJones_fiveLong_first_fourth_sameSign
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have ⟨opposite,terminal⟩ := squared_first_seven_unitJones_fiveLong_first_fourth_products
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds same unit
  have ⟨area,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨diff,_,bValue,bOpp,_,factored,exponents⟩ := fiveLongFirstFourthSame_normalized_data
    s b.signedCopies c.signedCopies d.signedCopies e.signedCopies f.signedCopies g.signedCopies z
    short same difference opposite terminal area rfl core
  change (Z=0 ∨ Z=1) at diff
  change B= -(1+C+(E+2)*F) at bValue
  change B*C<0 at bOpp
  change (E+2)*F*(12*C*C+fiveLongFirstFourthSameLinear id E F Z*C+
    fiveLongFirstFourthSameConstant id E F Z)=0 at factored
  rw [eZero] at bValue factored
  have cLong := c.scaled_signedCopies_long s short (bounds 2)
  have fLong := f.scaled_signedCopies_long s short (bounds 5)
  change F ≤ -3 ∨ 3 ≤ F at fLong
  have factorNe : (0+2)*F ≠ 0 := Int.mul_ne_zero (by decide) (by omega)
  have secondZero := (Int.mul_eq_zero.mp factored).resolve_left factorNe
  have quadratic : 4*C*C+(6-4*Z)*C+(5-2*Z)*(F-1)=0 := by
    have timesThree : 12*C*C+fiveLongFirstFourthSameLinear id 0 F Z*C+
        fiveLongFirstFourthSameConstant id 0 F Z = 3*(4*C*C+(6-4*Z)*C+(5-2*Z)*(F-1)) := by
      simp only [fiveLongFirstFourthSameLinear,fiveLongFirstFourthSameConstant,id_eq]
      grind only
    rw [timesThree] at secondZero
    exact (Int.mul_eq_zero.mp secondZero).resolve_left (by decide)
  obtain ⟨r,u,origin,nonneg,third,sixth⟩ :=
    firstFourthSumTwo_exists_curve B C F Z diff bValue bOpp cLong quadratic
  change List.ofFn (fiveLongFirstFourthSameExponents s E F Z C)=[s,b.signedCopies,c.signedCopies,
    d.signedCopies,e.signedCopies,f.signedCopies,g.signedCopies] at exponents
  rw [eZero] at exponents
  have word : ([a,b,c,d,e,f,g].map fun r => (r.second,r.signedCopies)) =
      firstFourthSumTwoRuns id s Z C F := by
    let flags := [false,true,false,true,false,true,false]
    have sameFlags := congrArg (List.zip flags) exponents
    have signed : List.zip flags [s,b.signedCopies,c.signedCopies,d.signedCopies,
        e.signedCopies,f.signedCopies,g.signedCopies] =
        ([a,b,c,d,e,f,g].map fun r => (r.second,r.signedCopies)) := by
      simp [flags,ha,hb,hc,hd,he,hf,hg,s]
    rw [← signed,← sameFlags]
    simp [firstFourthSumTwoRuns,id_eq,Int.zero_sub]
    rfl
  have thirdZero := signedSquaredRunThirdScaled_of_unitJones v [a,b,c,d,e,f,g] factor unit
  rw [word,signedSquaredRunThirdScaled_eq_transfer,third,sixth] at thirdZero
  exact Int.ne_of_lt (firstFourthSumTwo_traceThird_neg s Z r u short origin nonneg) thirdZero

private theorem reflected_first_fourth_excluded
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 2 ∨ k = 5 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) : False := by
  let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
  have reflectedUnit := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
  have boundsSwapped (k : Fin 7) : let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 5 ∨ k = 2 then r.copies = 1 else 3 ≤ r.copies := by
    simpa only [or_comm] using bounds k
  exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fourth
    seed f.dual e.dual d.dual c.dual b.dual a.dual g
    (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
    (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
    (sevenSquaredPrefixReflection_positive a b c d e f g positive) rfl
    (sevenSquaredPrefixReflection_fiveLong_bounds a b c d e f g 5 2 boundsSwapped) reflectedUnit

/-- Representatives after excluding the first-fourth case. -/
def sevenFiveLongRemainingAfterFirstFourth : List (Fin 7 × Fin 7) :=
  sevenFiveLongRemainingAfterSecondFourth.erase (0,3)

theorem sevenFiveLongRemainingAfterFirstFourth_eq :
    sevenFiveLongRemainingAfterFirstFourth = [(0,4),(1,4)] := by decide +kernel

/-- Two position representatives remain with five longer runs. -/
theorem squared_first_seven_unitJones_fiveLong_remaining_after_first_fourth
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 5)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    ∃ i j : Fin 7,
      (∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
        if k = i ∨ k = j then r.copies = 1 else 3 ≤ r.copies) ∧
      ((i,j) ∈ sevenFiveLongRemainingAfterFirstFourth ∨
        (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ∈ sevenFiveLongRemainingAfterFirstFourth) := by
  obtain ⟨i,j,bounds,representative⟩ := squared_first_seven_unitJones_fiveLong_remaining_after_second_fourth
    v a b c d e f g ha hb hc hd he hf hg positive count factor unit
  have originalDistinct : (i,j) ≠ ((0,3) : Fin 7 × Fin 7) := by
    intro same
    have first : i=0 := congrArg Prod.fst same
    have fourth : j=3 := congrArg Prod.snd same
    subst i
    subst j
    exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fourth
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have reflectedDistinct :
      (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ≠ ((0,3) : Fin 7 × Fin 7) := by
    intro same
    have jEq : sevenSquaredPrefixReflection j=0 := congrArg Prod.fst same
    have iEq : sevenSquaredPrefixReflection i=3 := congrArg Prod.snd same
    have sixth : j=sevenSquaredPrefixReflection 0 := by
      simpa only [sevenSquaredPrefixReflection_involutive] using congrArg sevenSquaredPrefixReflection jEq
    have third : i=sevenSquaredPrefixReflection 3 := by
      simpa only [sevenSquaredPrefixReflection_involutive] using congrArg sevenSquaredPrefixReflection iEq
    change j=5 at sixth
    change i=2 at third
    subst i
    subst j
    exact reflected_first_fourth_excluded v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  refine ⟨i,j,bounds,?_⟩
  rcases representative with original | reflected
  · exact Or.inl ((List.mem_erase_of_ne originalDistinct).mpr original)
  · exact Or.inr ((List.mem_erase_of_ne reflectedDistinct).mpr reflected)

end Jones.TL₄.FoldKernelTransfer
