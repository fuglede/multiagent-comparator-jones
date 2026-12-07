import Proofs.FourStrandSquaredSevenFourLongRefinement
import Proofs.FourStrandSquaredSevenFiveLongEndPrefixDetection

/-! The second-fifth configuration with a short terminal run. -/

namespace Jones.TL₄.FoldKernelTransfer

private def shortPositions : List (Fin 7) := [1,4,6]

private def terminalProfile (w : List Int) : Bool :=
  (w[1]!.natAbs == 1) && (w[4]!.natAbs == 1) &&
    (w[0]!.sign*w[2]!.sign == -1) && (w[3]!.sign*w[5]!.sign == -1) &&
    (w[4]!.sign == w[0]!.sign*w[1]!.sign*w[3]!.sign)

private def rejects (width : Nat) (w : List Int) : Bool :=
  sevenSquaredPackedBandReject width w || sevenSquaredPackedBandReject width (sevenSquaredReflectPrefix w)

private def terminalCheck : Bool :=
  ((sevenSquaredExponentTemplates (sevenSquaredCapThreeChoices shortPositions)).map List.ofFn).all fun w =>
    rejects 4 w || terminalProfile w || (sevenSquaredCapFourRefinements w).all (rejects 6)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem terminalCheck_checked : terminalCheck = true := by decide +kernel

/-- The second and fifth short runs are single squares and the other
long runs satisfy the same sign constraints as in the five-longer-run case. -/
theorem squared_first_seven_unitJones_fourLong_second_fifth_terminal_profile
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k ∈ ([1,4,6] : List (Fin 7)) then r.copies ≤ 2 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩=oneCoefficient) :
    b.copies=1 ∧ e.copies=1 ∧ a.signedCopies*c.signedCopies<0 ∧ d.signedCopies*f.signedCopies<0 ∧
      e.signedCopies.sign=a.signedCopies.sign*b.signedCopies.sign*d.signedCopies.sign := by
  let word := [a,b,c,d,e,f,g].map KernelRun.signedCopies
  let w := word.map (capSquaredExponent 3)
  let wide := word.map (capSquaredExponent 4)
  have noReject (n : Nat) :
      rejects n (word.map (capSquaredExponent ((n+3)/2)))=false := by
    have passed := sevenSquaredPackedBandPair_of_unitJones n v a b c d e f g ha hb hc hd he hf hg positive factor unit
    have ⟨first,second⟩ := Bool.and_eq_true_iff.mp passed
    change (!sevenSquaredPackedBandReject n (word.map _))=true at first
    change (!sevenSquaredPackedBandReject n (sevenSquaredReflectPrefix (word.map _)))=true at second
    simp [rejects,show sevenSquaredPackedBandReject n (word.map _)=false by simpa using first,
      show sevenSquaredPackedBandReject n (sevenSquaredReflectPrefix (word.map _))=false by simpa using second]
  have h4 : rejects 4 w=false := noReject 4
  have h6 : rejects 6 wide=false := noReject 6
  have mem := sevenSquaredCapThreeTemplate_mem a b c d e f g shortPositions positive bounds
  have hit := List.all_eq_true.mp terminalCheck_checked w mem
  rw [h4,Bool.false_or] at hit
  have good : terminalProfile w=true := by
    rcases Bool.or_eq_true_iff.mp hit with good | expanded
    · exact good
    have entry := List.all_eq_true.mp expanded wide (sevenSquaredCapFourRefinement_mem word)
    rw [h6] at entry
    contradiction
  change ((((capSquaredExponent 3 b.signedCopies).natAbs == 1) &&
    ((capSquaredExponent 3 e.signedCopies).natAbs == 1) &&
    ((capSquaredExponent 3 a.signedCopies).sign*(capSquaredExponent 3 c.signedCopies).sign == -1) &&
    ((capSquaredExponent 3 d.signedCopies).sign*(capSquaredExponent 3 f.signedCopies).sign == -1) &&
    ((capSquaredExponent 3 e.signedCopies).sign ==
      (capSquaredExponent 3 a.signedCopies).sign*(capSquaredExponent 3 b.signedCopies).sign*
        (capSquaredExponent 3 d.signedCopies).sign)))=true at good
  simp only [b.capThree_eq_of_short (bounds 1),e.capThree_eq_of_short (bounds 4),KernelRun.signedCopies_natAbs,
    capSquaredExponent_sign 3 (by decide),Bool.and_eq_true,beq_iff_eq,← Int.sign_mul,
    Int.sign_eq_neg_one_iff_neg] at good
  exact ⟨good.1.1.1.1,good.1.1.1.2,good.1.1.2,good.1.2,by simpa only [Int.sign_mul] using good.2⟩

end Jones.TL₄.FoldKernelTransfer
