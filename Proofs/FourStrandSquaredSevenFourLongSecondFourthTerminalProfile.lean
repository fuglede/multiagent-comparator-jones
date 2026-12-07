import Proofs.FourStrandSquaredSevenFourLongRefinement
import Proofs.FourStrandSquaredSevenFiveLongEndPrefixDetection

/-! The two nonterminal short runs have equal unit signed exponents. -/

namespace Jones.TL₄.FoldKernelTransfer

private def rejects (width : Nat) (w : List Int) : Bool :=
  sevenSquaredPackedBandReject width w || sevenSquaredPackedBandReject width (sevenSquaredReflectPrefix w)

/-- Check a profile after the cap-three band, refining the rows that need a wider band. -/
def sevenSquaredRefinedProfileCheck (short : List (Fin 7)) (profile : List Int → Bool) : Bool :=
  ((sevenSquaredExponentTemplates (sevenSquaredCapThreeChoices short)).map List.ofFn).all fun w =>
    rejects 4 w || profile w || (sevenSquaredCapFourRefinements w).all (rejects 6)

theorem sevenSquaredRefinedProfile_of_checked (short : List (Fin 7)) (profile : List Int → Bool)
    (checked : sevenSquaredRefinedProfileCheck short profile=true) (word : List Int)
    (mem : word.map (capSquaredExponent 3) ∈
      (sevenSquaredExponentTemplates (sevenSquaredCapThreeChoices short)).map List.ofFn)
    (passes : ∀ width : Nat, let w := word.map (capSquaredExponent ((width+3)/2))
      ((!sevenSquaredPackedBandReject width w) &&
        (!sevenSquaredPackedBandReject width (sevenSquaredReflectPrefix w))) = true) :
    profile (word.map (capSquaredExponent 3)) = true := by
  let w := word.map (capSquaredExponent 3)
  let wide := word.map (capSquaredExponent 4)
  have noReject (n : Nat) : rejects n (word.map (capSquaredExponent ((n+3)/2)))=false := by
    have ⟨first,second⟩ := Bool.and_eq_true_iff.mp (passes n)
    simp [rejects,show sevenSquaredPackedBandReject n (word.map _)=false by simpa using first,
      show sevenSquaredPackedBandReject n (sevenSquaredReflectPrefix (word.map _))=false by simpa using second]
  have h4 : rejects 4 w=false := noReject 4
  have h6 : rejects 6 wide=false := noReject 6
  have hit := List.all_eq_true.mp checked w mem
  rw [h4,Bool.false_or] at hit
  rcases Bool.or_eq_true_iff.mp hit with good | expanded
  · exact good
  have entry := List.all_eq_true.mp expanded wide (sevenSquaredCapFourRefinement_mem word)
  rw [h6] at entry
  contradiction

private def positions : List (Fin 7) := [1,3,6]

private def equalSingles (w : List Int) : Bool :=
  w[1]! == w[3]! && w[1]!.natAbs == 1

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem equalSingles_checked : sevenSquaredRefinedProfileCheck positions equalSingles=true := by
  decide +kernel

/-- When the second, fourth, and seventh runs are short, the first two
of these runs are single squares with equal signed exponents. -/
theorem squared_first_seven_unitJones_fourLong_second_fourth_terminal_profile
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k ∈ ([1,3,6] : List (Fin 7)) then r.copies ≤ 2 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩=oneCoefficient) :
    b.signedCopies=d.signedCopies ∧ b.copies=1 := by
  let word := [a,b,c,d,e,f,g].map KernelRun.signedCopies
  have mem := sevenSquaredCapThreeTemplate_mem a b c d e f g positions positive bounds
  have valid := sevenSquaredRefinedProfile_of_checked positions equalSingles equalSingles_checked word mem
    (fun n => sevenSquaredPackedBandPair_of_unitJones n v a b c d e f g ha hb hc hd he hf hg positive factor unit)
  change ((capSquaredExponent 3 b.signedCopies == capSquaredExponent 3 d.signedCopies) &&
    ((capSquaredExponent 3 b.signedCopies).natAbs == 1))=true at valid
  simpa only [b.capThree_eq_of_short (bounds 1),d.capThree_eq_of_short (bounds 3),
    b.signedCopies_natAbs,Bool.and_eq_true,beq_iff_eq] using valid

end Jones.TL₄.FoldKernelTransfer
