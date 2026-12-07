import Proofs.FourStrandSquaredSevenFourLongBands

/-! The paired bands fix the signs when all three endpoint runs are short. -/

namespace Jones.TL₄.FoldKernelTransfer

private def endpointPositions : List (Fin 7) := [0,5,6]

private def endpointCheck : Bool :=
  ((sevenSquaredExponentTemplates (sevenSquaredCapThreeChoices endpointPositions)).map List.ofFn).all fun w =>
    sevenSquaredPackedBandReject 4 w ||
      sevenSquaredPackedBandReject 4 (sevenSquaredReflectPrefix w) ||
      (w[0]! == 1 && w[5]! == -1 && w[6]! == 1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem endpointCheck_checked : endpointCheck = true := by decide +kernel

/-- If the short positions are the first, sixth, and seventh, then their
signed exponents in a unit-Jones candidate are (1,-1,1). -/
theorem squared_first_seven_unitJones_fourLong_endpoint_signs
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k ∈ ([0,5,6] : List (Fin 7)) then r.copies ≤ 2 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩=oneCoefficient) :
    a.signedCopies=1 ∧ f.signedCopies= -1 ∧ g.signedCopies=1 := by
  let w := ([a,b,c,d,e,f,g].map KernelRun.signedCopies).map (capSquaredExponent 3)
  have shortA : a.copies ≤ 2 := bounds 0
  have shortF : f.copies ≤ 2 := bounds 5
  have shortG : g.copies ≤ 2 := bounds 6
  have mem := sevenSquaredCapThreeTemplate_mem a b c d e f g endpointPositions positive bounds
  have passed := sevenSquaredPackedBandPair_of_unitJones 4 v a b c d e f g ha hb hc hd he hf hg positive factor unit
  change ((!sevenSquaredPackedBandReject 4 w) &&
    (!sevenSquaredPackedBandReject 4 (sevenSquaredReflectPrefix w))) = true at passed
  have hit := List.all_eq_true.mp endpointCheck_checked w mem
  have ⟨first,second⟩ := Bool.and_eq_true_iff.mp passed
  have orig : sevenSquaredPackedBandReject 4 w=false := by simpa using first
  have dual : sevenSquaredPackedBandReject 4 (sevenSquaredReflectPrefix w)=false := by simpa using second
  simp only [orig,dual,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hit
  change (capSquaredExponent 3 a.signedCopies=1 ∧ capSquaredExponent 3 f.signedCopies= -1) ∧
    capSquaredExponent 3 g.signedCopies=1 at hit
  rw [a.capThree_eq_of_short shortA,f.capThree_eq_of_short shortF,g.capThree_eq_of_short shortG] at hit
  exact ⟨hit.1.1,hit.1.2,hit.2⟩

end Jones.TL₄.FoldKernelTransfer
