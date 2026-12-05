import Proofs.SingletonCutUnitFactors
import Proofs.TwoStrandDetection

/-! Jones detection for four-strand knot words with a singleton middle generator. -/

namespace Jones.SingletonCut

private theorem lift_step (offset : Nat) (fits : offset+k ≤ n) {u v : BraidWord k}
    (move : BraidStep u v) : BraidStep (u.map (liftCrossing offset fits)) (v.map (liftCrossing offset fits)) := by
  let col (i : Fin k) : Fin n := ⟨i.val+offset,by have := i.isLt; omega⟩
  induction move with
  | cancel i s => exact BraidStep.cancel (col i) s
  | commute i j sep =>
    exact BraidStep.commute (col i) (col j) (by dsimp [col]; omega)
  | braid i j adj =>
    exact BraidStep.braid (col i) (col j) (by dsimp [col]; omega)
  | context front back _ ih =>
    simpa only [List.map_append] using (BraidStep.context
      (front.map (liftCrossing offset fits)) (back.map (liftCrossing offset fits)) ih)

private theorem lift_artin (offset : Nat) (fits : offset+k ≤ n) {u v : BraidWord k}
    (move : SignedArtin.Equivalent u v) :
    SignedArtin.Equivalent (u.map (liftCrossing offset fits)) (v.map (liftCrossing offset fits)) := by
  induction move with
  | step step => exact .step (lift_step offset fits step)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem two_single_letters (low seamSign high : Sign) :
    IsUnknot ⟨3,word seamSign ([⟨0,low⟩] : BraidWord 1) ([⟨0,high⟩] : BraidWord 1)⟩ := by
  have removeRight : MarkovStep ⟨2,[⟨1,seamSign⟩,⟨0,low⟩]⟩
      ⟨3,word seamSign ([⟨0,low⟩] : BraidWord 1) ([⟨0,high⟩] : BraidWord 1)⟩ :=
    .stabilize [⟨1,seamSign⟩,⟨0,low⟩] high
  have cycle : MarkovStep ⟨2,[⟨1,seamSign⟩,⟨0,low⟩]⟩ ⟨2,[⟨0,low⟩,⟨1,seamSign⟩]⟩ :=
    .cycle [⟨1,seamSign⟩] [⟨0,low⟩]
  have removeSeam : MarkovStep ⟨1,[⟨0,low⟩]⟩ ⟨2,[⟨0,low⟩,⟨1,seamSign⟩]⟩ :=
    .stabilize [⟨0,low⟩] seamSign
  exact (MarkovEquivalent.step removeRight).symm.trans ((MarkovEquivalent.step cycle).trans
    ((MarkovEquivalent.step removeSeam).symm.trans (MarkovEquivalent.step (.stabilize [] low)).symm))

/-- A four-strand unit-Jones knot whose middle generator occurs once is an unknot. -/
theorem detects_for_four_strands_middle_singleton (w : BraidWord 3)
    (once : (w.map Crossing.index).count 1 = 1) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  have factors : ∃ low high : BraidWord 1, ∃ s : Sign,
      MarkovEquivalent ⟨3,w⟩ ⟨3,word s low high⟩ ∧ IsKnot ⟨1,low⟩ ∧ IsKnot ⟨1,high⟩ ∧
      (jonesCoefficient ⟨3,w⟩ = oneCoefficient ↔
        jonesCoefficient ⟨1,low⟩ = oneCoefficient ∧ jonesCoefficient ⟨1,high⟩ = oneCoefficient) :=
    unit_factors_at ⟨3,w⟩ (⟨1,by decide⟩ : Fin 3) once knot
  obtain ⟨low,high,s,grouped,_,_,iffUnit⟩ := factors
  obtain ⟨lowUnit,highUnit⟩ := iffUnit.mp unit
  obtain ⟨a,reduceLow⟩ := TwoStrand.artin_single_of_unit low lowUnit
  obtain ⟨b,reduceHigh⟩ := TwoStrand.artin_single_of_unit high highUnit
  let left : Crossing 1 → Crossing 3 := liftCrossing 0 (by decide)
  let right : Crossing 1 → Crossing 3 := liftCrossing 2 (by decide)
  let c : Crossing 3 := ⟨seam 1 1,s⟩
  have lowStep := (lift_artin 0 (by decide : 0+1 ≤ 3) reduceLow).context [c] (high.map right)
  have highStep := (lift_artin 2 (by decide : 2+1 ≤ 3) reduceHigh).context [c,left ⟨0,a⟩] []
  have lowMove : MarkovEquivalent ⟨3,word s low high⟩
      ⟨3,word s ([⟨0,a⟩] : BraidWord 1) high⟩ := by
    simpa only [word,c,right,List.append_assoc,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,show 1+1 = 2 from rfl] using lowStep.markov
  have highMove : MarkovEquivalent ⟨3,word s ([⟨0,a⟩] : BraidWord 1) high⟩
      ⟨3,word s ([⟨0,a⟩] : BraidWord 1) ([⟨0,b⟩] : BraidWord 1)⟩ := by
    simpa only [word,c,left,List.append_assoc,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,List.append_nil,show 1+1 = 2 from rfl] using highStep.markov
  exact grouped.trans (lowMove.trans (highMove.trans (two_single_letters a s b)))

end Jones.SingletonCut
