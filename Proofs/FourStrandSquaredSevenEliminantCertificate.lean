import Proofs.FourStrandSquaredSevenEliminantNegThree
import Proofs.FourStrandSquaredSevenEliminantNegTwo
import Proofs.FourStrandSquaredSevenEliminantNegOne
import Proofs.FourStrandSquaredSevenEliminantOne
import Proofs.FourStrandSquaredSevenEliminantTwo
import Proofs.FourStrandSquaredSevenEliminantThree

/-! Certified seven-run exclusions from the area-eliminated second derivative. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- All certified capped inputs for the five-variable sign test. -/
def sevenSecondEliminantCertifiedInputs : List SevenSecondEliminantInput :=
  sevenSecondEliminantInputsNegThree ++ sevenSecondEliminantInputsNegTwo ++
  sevenSecondEliminantInputsNegOne ++ sevenSecondEliminantInputsOne ++
  sevenSecondEliminantInputsTwo ++ sevenSecondEliminantInputsThree

/-- Every input in the combined table is rejected by the sign test. -/
theorem sevenSecondEliminantCertifiedInputs_checked :
    sevenSecondEliminantCertifiedInputs.all (·.rejected) = true := by
  simp [sevenSecondEliminantCertifiedInputs,List.all_append,
    sevenSecondEliminantInputsNegThree_checked,sevenSecondEliminantInputsNegTwo_checked,
    sevenSecondEliminantInputsNegOne_checked,sevenSecondEliminantInputsOne_checked,
    sevenSecondEliminantInputsTwo_checked,sevenSecondEliminantInputsThree_checked]

/-- A unit-Jones first-to-first seed cannot have a certified capped input. -/
theorem squared_first_seven_unitJones_excludes_certified_eliminant_input
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let x := a.signedCopies+c.signedCopies+e.signedCopies
    let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
    (capSquaredExponent 3 a.signedCopies, capSquaredExponent 3 b.signedCopies,
     capSquaredExponent 3 c.signedCopies, capSquaredExponent 3 d.signedCopies,
     capSquaredExponent 3 f.signedCopies, z) ∉ sevenSecondEliminantCertifiedInputs := by
  dsimp only
  intro mem
  have check := List.all_eq_true.mp sevenSecondEliminantCertifiedInputs_checked _ mem
  have actual := sevenSecondEliminantReject_eq_false_of_unitJones v a b c d e f g ha hb hc hd he hf hg factor unit
  exact Bool.noConfusion (check.symm.trans actual)

end Jones.TL₄.FoldKernelTransfer
