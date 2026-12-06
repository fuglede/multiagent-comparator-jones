import Proofs.FourStrandSquaredSevenFiveLongFifthOppositeDetection
import Proofs.FourStrandSquaredSevenFiveLongFifthEqualDetection
import Proofs.FourStrandSquaredSevenFiveLongFirstFourthSumTwoDetection

/-! Exclude the first-fifth position pair and its prefix reflection. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- The first and fifth single squares exclude unit Jones when the other
five alternating runs have at least three squares. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fifth
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 4 then r.copies = 1 else 3 ≤ r.copies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  have shortA := a.signedCopies_of_single_square (bounds 0)
  have shortE := e.signedCopies_of_single_square (bounds 4)
  have signs : e.signedCopies=a.signedCopies ∨ e.signedCopies= -a.signedCopies := by omega
  rcases signs with same | opposite
  · exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fifth_equal
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds same
  · exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fifth_opposite
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds opposite

private theorem reflected_first_fifth_excluded
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 1 ∨ k = 5 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) : False := by
  let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
  have reflectedUnit := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
  have swapped (k : Fin 7) : let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 5 ∨ k = 1 then r.copies = 1 else 3 ≤ r.copies := by
    simpa only [or_comm] using bounds k
  exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fifth
    seed f.dual e.dual d.dual c.dual b.dual a.dual g
    (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
    (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
    (sevenSquaredPrefixReflection_positive a b c d e f g positive) rfl
    (sevenSquaredPrefixReflection_fiveLong_bounds a b c d e f g 5 1 swapped) reflectedUnit

private theorem reflected_pair_eq {i j a b : Fin 7}
    (pair : (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) = (a,b)) :
    (i,j) = (sevenSquaredPrefixReflection b,sevenSquaredPrefixReflection a) := by
  have jEq : sevenSquaredPrefixReflection j=a := congrArg Prod.fst pair
  have iEq : sevenSquaredPrefixReflection i=b := congrArg Prod.snd pair
  apply Prod.ext
  · simpa only [sevenSquaredPrefixReflection_involutive] using congrArg sevenSquaredPrefixReflection iEq
  · simpa only [sevenSquaredPrefixReflection_involutive] using congrArg sevenSquaredPrefixReflection jEq

/-- The second and fifth positions are the only possible single squares
in a seven-run unit-Jones candidate with five longer runs. -/
theorem squared_first_seven_unitJones_fiveLong_remaining_second_fifth
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 5)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 1 ∨ k = 4 then r.copies = 1 else 3 ≤ r.copies := by
  obtain ⟨i,j,bounds,representative⟩ := squared_first_seven_unitJones_fiveLong_remaining_after_first_fourth
    v a b c d e f g ha hb hc hd he hf hg positive count factor unit
  rw [sevenFiveLongRemainingAfterFirstFourth_eq] at representative
  rcases representative with original | reflected
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at original
    rcases original with pair | pair
    · have h₁ : i=0 := congrArg Prod.fst pair
      have h₂ : j=4 := congrArg Prod.snd pair
      subst i
      subst j
      exact (normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fifth
        v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit).elim
    · have h₁ : i=1 := congrArg Prod.fst pair
      have h₂ : j=4 := congrArg Prod.snd pair
      subst i
      subst j
      exact bounds
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at reflected
    rcases reflected with pair | pair
    · have original : (i,j) = (1,5) := reflected_pair_eq pair
      have h₁ : i=1 := congrArg Prod.fst original
      have h₂ : j=5 := congrArg Prod.snd original
      subst i
      subst j
      exact (reflected_first_fifth_excluded v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit).elim
    · have original : (i,j) = (1,4) := reflected_pair_eq pair
      have h₁ : i=1 := congrArg Prod.fst original
      have h₂ : j=4 := congrArg Prod.snd original
      subst i
      subst j
      exact bounds

end Jones.TL₄.FoldKernelTransfer
