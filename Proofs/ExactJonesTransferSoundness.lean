import Proofs.ExactJonesTransferAlgebra

/-! Transfer correctness for an array implementation of a checked matching model. -/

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

end Jones.ExactEvaluator
