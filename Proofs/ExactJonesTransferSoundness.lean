import Proofs.ExactJonesTransferAlgebra
import Proofs.ExactJonesMatchingClosure
import Proofs.ExactJonesMatchingCapRows
import Proofs.ClosurePermutation

/-! Coefficient-wise correctness of the executable array and hash-map transfer. -/

namespace Jones.ExactEvaluator

open SparseLaurent BoundaryMatchingTransfer

private theorem suffixValue_eq_weightedSum (a : Rat) (ha : a ≠ 0) (model : Model n M)
    (encode : M → Matching) (closes : ∀ m, closureCircles (encode m) (n+1) = model.closes m)
    (cap : ∀ (m : M) (i : Fin n),
      let raw := addCup (encode m) (n+1) i.val
      let step := model.appendSmoothing m (i,true)
      raw.1 = encode step.2 ∧ (if raw.2 then 1 else 0) = step.1)
    (vertical : ∀ m i, model.appendSmoothing m (i,false) = (0,m))
    (positive : ∀ m, 0 < model.closes m) (w : BraidWord n) (m : M) :
    matchingSuffixValue a w (encode m) = weightedSum model a m w := by
  induction w generalizing m with
  | nil => simp [matchingSuffixValue,closes]
  | cons c w ih =>
    rw [matchingSuffixValue,weightedSum_cons model a ha vertical positive,crossingValue]
    let raw := addCup (encode m) (n+1) c.index.val
    let step := model.appendSmoothing m (c.index,true)
    change a^c.sign.exponent*matchingSuffixValue a w (encode m)+
      a^(-c.sign.exponent)*(if raw.2 then TwoPassTrace.loopValue a else 1)*matchingSuffixValue a w raw.1 =
      a^c.sign.exponent*weightedSum model a m w+
        a^(-c.sign.exponent)*TwoPassTrace.loopValue a^step.1*weightedSum model a step.2 w
    have agrees : raw.1 = encode step.2 ∧ (if raw.2 then 1 else 0) = step.1 := cap m c.index
    rw [agrees.1,ih,ih,← agrees.2]
    cases raw.2 <;> simp [Rat.pow_zero,Rat.pow_one]

/-- Coefficient-wise correctness of the executable transfer given a
checked matching model whose operations agree with the array operations. -/
theorem fastPolynomial_correct_of_model (model : Model n M) (encode : M → Matching)
    (identity : encode model.identity = identityMatching (n+1))
    (closes : ∀ m, closureCircles (encode m) (n+1) = model.closes m)
    (cap : ∀ (m : M) (i : Fin n),
      let raw := addCup (encode m) (n+1) i.val
      let step := model.appendSmoothing m (i,true)
      raw.1 = encode step.2 ∧ (if raw.2 then 1 else 0) = step.1)
    (vertical : ∀ m i, model.appendSmoothing m (i,false) = (0,m))
    (positive : ∀ m, 0 < model.closes m) (w : BraidWord n) (e : Int) :
    coefficient (fastPolynomial ⟨n,w⟩) e = jonesCoefficient ⟨n,w⟩ e := by
  rw [← referencePolynomial_correct]
  refine congrFun (coefficient_eq_of_evaluations _ _ ?_) e
  intro a ha
  rw [evaluate_fastPolynomial a ha,← identity,suffixValue_eq_weightedSum a ha model encode closes cap vertical positive,
    evaluate_reference_eq_weightedSum model a ha]

private abbrev ValidMatching (n : Nat) := {m : Matching // MatchingValid n m}

private def matchingStep (m : ValidMatching (n+1)) (s : Smoothing n) : Nat × ValidMatching (n+1) :=
  if s.2 then
    let step := addCup m.val (n+1) s.1.val
    (step.2.toNat,⟨step.1,addCup_valid m.property (Nat.succ_lt_succ s.1.isLt)⟩)
  else (0,m)

/-- The checked smoothing model of the exact evaluator's partner arrays. -/
private def arrayModel (n : Nat) : Model n (ValidMatching (n+1)) where
  identity := ⟨identityMatching (n+1),identityMatching_valid (n+1)⟩
  diagram m := matchingDiagram (n+1) m.val
  appendSmoothing := matchingStep
  closes m := closureCircles m.val (n+1)
  empty := by
    change ComponentFrontier.frontierCount ([] : List (Fin n × Routing)) = closureCircles (identityMatching (n+1)) (n+1)
    rw [ComponentFrontier.frontierCount_correct,closureCircles_identity]
    exact (ClosurePermutation.componentCount_eq_cycleCount ([] : BraidWord n)).trans
      (ClosurePermutation.cycleCount_nil n)
  firstRow := by
    rintro ⟨i,b⟩
    cases b
    · simpa [matchingStep,Smoothing.routing] using matching_first_vertical i
    · exact matching_first_cap i
  nextRow := by
    rintro ⟨m,h⟩ ⟨i,b⟩
    cases b
    · simpa [matchingStep,Smoothing.routing] using matching_next_vertical i h (by decide : 0 < 1)
    · exact matching_next_cap i h (by decide : 0 < 1)
  closure m := (closureCircles_correct m.property (by decide : 0 < 1)).symm

/-- The fast matching transfer computes every challenge coefficient, for any braid. -/
theorem fastPolynomial_correct (b : Braid) (e : Int) :
    coefficient (fastPolynomial b) e = jonesCoefficient b e := by
  obtain ⟨n,w⟩ := b
  apply fastPolynomial_correct_of_model (arrayModel n) Subtype.val rfl (fun _ => rfl)
  · intro m i
    change (addCup m.val (n+1) i.val).1 = (addCup m.val (n+1) i.val).1 ∧
      (if (addCup m.val (n+1) i.val).2 then 1 else 0) = (addCup m.val (n+1) i.val).2.toNat
    exact ⟨rfl,by cases (addCup m.val (n+1) i.val).2 <;> rfl⟩
  · intro m i
    rfl
  · intro m
    exact closureCircles_positive m.property (Nat.succ_pos n)

end Jones.ExactEvaluator
