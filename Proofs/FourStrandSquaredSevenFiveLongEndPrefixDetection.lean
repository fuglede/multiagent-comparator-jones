import Proofs.FourStrandSquaredSevenFiveLongEndPrefix
import Proofs.FourStrandSquaredSevenFiveLongEndPrefixProfiles
import Proofs.FourStrandSquaredSevenFiveLongPositions

/-! Exclude the two single squares at the ends of the six-run prefix. -/

namespace Jones.TL₄.FoldKernelTransfer

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private theorem profiles_rejected (z : Int) (difference : z = 0 ∨ z = 1) :
    sevenFiveLongEndPrefixProfiles.all (sevenFiveLongEndPrefixReject z) = true := by
  rcases difference with rfl | rfl <;> decide +kernel

/-- A single-square run has one of the two unit signed exponents. -/
theorem KernelRun.signedCopies_of_single_square (r : KernelRun) (one : r.copies = 1) :
    r.signedCopies = 1 ∨ r.signedCopies = -1 := by
  unfold KernelRun.signedCopies
  rw [one]
  cases r.sign <;> decide

@[simp] theorem KernelRun.signedCopies_natAbs (r : KernelRun) : r.signedCopies.natAbs = r.copies := by
  obtain ⟨side,sign,n⟩ := r
  cases sign <;> simp [KernelRun.signedCopies,Sign.exponent]

/-- A seven-run seed with five longer runs cannot have unit Jones
if the two single squares occupy the first and sixth positions. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_endPrefix
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 5 then r.copies = 1 else 3 ≤ r.copies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let w := [a,b,c,d,e,f,g].map KernelRun.signedCopies
  let x := a.signedCopies+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  have survived := sevenFiveLongPairSurvivors_mem_of_unitJones v a b c d e f g
    ha hb hc hd he hf hg positive factor 0 5 bounds unit
  change w.map (capSquaredExponent 3) ∈ sevenFiveLongPairSurvivors 0 5 at survived
  rw [sevenFiveLongPairSurvivors_zero_five] at survived
  have ⟨area,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have shortA : a.copies = 1 := bounds 0
  have shortF : f.copies = 1 := bounds 5
  have fails : sevenFiveLongEndPrefixReject z (w.map (capSquaredExponent 3)) = false :=
    sevenFiveLongEndPrefixReject_eq_false_of_area_and_core
      a.signedCopies b.signedCopies c.signedCopies d.signedCopies e.signedCopies f.signedCopies
      g.signedCopies z (a.signedCopies_of_single_square shortA) (f.signedCopies_of_single_square shortF)
      (c.signedCopies_ne_zero (positive c (by simp))) (d.signedCopies_ne_zero (positive d (by simp))) area core
  have hit := List.all_eq_true.mp (profiles_rejected z difference) _ survived
  exact Bool.noConfusion (hit.symm.trans fails)

/-- The remaining five-longer-run pairs up to prefix duality. -/
def sevenFiveLongRemainingUnitPositionRepresentatives : List (Fin 7 × Fin 7) :=
  sevenFiveLongUnitPositionRepresentatives.erase (0,5)

/-- The arithmetic exclusion leaves five position representatives. -/
theorem squared_first_seven_unitJones_fiveLong_remaining_positions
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
      ((i,j) ∈ sevenFiveLongRemainingUnitPositionRepresentatives ∨
        (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ∈
          sevenFiveLongRemainingUnitPositionRepresentatives) := by
  obtain ⟨i,j,gap,inPrefix,bounds⟩ := squared_first_seven_unitJones_fiveLong_unit_positions
    v a b c d e f g ha hb hc hd he hf hg positive count factor unit
  have distinct : (i,j) ≠ ((0,5) : Fin 7 × Fin 7) := by
    intro same
    have first : i = 0 := congrArg Prod.fst same
    have sixth : j = 5 := congrArg Prod.snd same
    subst i
    subst j
    exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_endPrefix
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have reflectedDistinct :
      (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ≠ ((0,5) : Fin 7 × Fin 7) := by
    intro same
    have jEq : sevenSquaredPrefixReflection j = 0 := congrArg Prod.fst same
    have iEq : sevenSquaredPrefixReflection i = 5 := congrArg Prod.snd same
    have jEq' := congrArg sevenSquaredPrefixReflection jEq
    have iEq' := congrArg sevenSquaredPrefixReflection iEq
    rw [sevenSquaredPrefixReflection_involutive] at jEq' iEq'
    exact distinct (Prod.ext iEq' jEq')
  refine ⟨i,j,bounds,?_⟩
  rcases sevenFiveLongUnitPosition_representative i j gap inPrefix with original | reflected
  · exact Or.inl ((List.mem_erase_of_ne distinct).mpr original)
  · exact Or.inr ((List.mem_erase_of_ne reflectedDistinct).mpr reflected)

end Jones.TL₄.FoldKernelTransfer
