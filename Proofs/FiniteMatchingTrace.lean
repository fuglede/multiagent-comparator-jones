import Proofs.BoundaryMatchingTransfer
import Proofs.TwoPassJonesEvaluation
import Init.Data.Vector.OfFn

/-!
# A vector recurrence for a finite boundary matching model
-/

namespace Jones.BoundaryMatchingTransfer

open Lean.Grind SparseLaurent

/-- Store the suffix trace at every matching. A crossing needs two
lookups per matching, regardless of the length of the suffix. -/
def traceVector {K : Type} [Semiring K] (model : Model n (Fin k))
    (weight : Sign → Bool → Nat → K) (terminal : Nat → K) : BraidWord n → Vector K k
  | [] => Vector.ofFn fun m => terminal (model.closes m)
  | c :: w =>
    let tail := traceVector model weight terminal w
    Vector.ofFn fun m =>
      let straight := model.appendSmoothing m (c.index,false)
      let cap := model.appendSmoothing m (c.index,true)
      weight c.sign false straight.1 * tail[straight.2.val] +
        weight c.sign true cap.1 * tail[cap.2.val]

def smoothingWeight (a : Rat) (s : Sign) (cap : Bool) (loops : Nat) : Rat :=
  a ^ (if cap then -s.exponent else s.exponent) * TwoPassTrace.loopValue a ^ loops

/-- The vector with one loop factor for each completed circle, including
those closed at the final matching. -/
def rationalTrace (model : Model n (Fin k)) (a : Rat) (w : BraidWord n) : Vector Rat k :=
  traceVector model (smoothingWeight a) (fun circles => TwoPassTrace.loopValue a ^ circles) w

private def smoothingStates : BraidWord n → List (List (Smoothing n) × Int)
  | [] => [([],0)]
  | c :: w =>
    (smoothingStates w).flatMap fun (rs,e) =>
      [((c.index,false) :: rs,e+c.sign.exponent),((c.index,true) :: rs,e-c.sign.exponent)]

private theorem bracketStates_smoothingStates (w : BraidWord n) :
    bracketStates w = (smoothingStates w).map fun (ss,e) => (smoothingRows ss,e) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [bracketStates, ih, smoothingStates, List.flatMap_map, List.map_flatMap,
      List.map_cons, List.map_nil, smoothingRows, Smoothing.routing,
      Bool.false_eq_true, ite_false, ite_true]

private def stateValue (model : Model n (Fin k)) (a : Rat) (m : Fin k)
    (state : List (Smoothing n) × Int) : Rat :=
  a ^ state.2 * TwoPassTrace.loopValue a ^ model.count m state.1

private theorem prepend_stateValue (model : Model n (Fin k)) (a : Rat) (ha : a ≠ 0)
    (m : Fin k) (c : Crossing n) (cap : Bool) (state : List (Smoothing n) × Int) :
    let step := model.appendSmoothing m (c.index,cap)
    stateValue model a m ((c.index,cap) :: state.1,
        state.2 + (if cap then -c.sign.exponent else c.sign.exponent)) =
      smoothingWeight a c.sign cap step.1 * stateValue model a step.2 state := by
  simp only [stateValue,Model.count,smoothingWeight,Rat.zpow_add ha,Semiring.pow_add]
  grind

private theorem sum_branches (states : List α) (f g : α → Rat) :
    ((states.flatMap fun p => [f p,g p]).sum) =
      (states.map f).sum + (states.map g).sum := by
  induction states with
  | nil => simp [Rat.zero_add]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons, ih]
    grind

private theorem sum_scale (states : List α) (c : Rat) (f : α → Rat) :
    (states.map fun x => c * f x).sum = c * (states.map f).sum := by
  induction states with
  | nil => simp
  | cons x xs ih => simp [ih,Rat.mul_add]

private theorem rationalTrace_states (model : Model n (Fin k)) (a : Rat) (ha : a ≠ 0)
    (w : BraidWord n) (m : Fin k) :
    (rationalTrace model a w)[m.val] =
      ((smoothingStates w).map (stateValue model a m)).sum := by
  induction w generalizing m with
  | nil =>
    simp [rationalTrace,traceVector,smoothingStates,stateValue,Model.count,Rat.add_zero]
  | cons c w ih =>
    simp only [rationalTrace,traceVector,Vector.getElem_ofFn] at ih ⊢
    rw [ih,ih]
    simp only [smoothingStates,List.map_flatMap,List.map_cons,List.map_nil,sum_branches]
    have straight (ss : List (Smoothing n) × Int) :
        stateValue model a m ((c.index,false) :: ss.1,ss.2+c.sign.exponent) =
          smoothingWeight a c.sign false (model.appendSmoothing m (c.index,false)).1 *
            stateValue model a (model.appendSmoothing m (c.index,false)).2 ss :=
      prepend_stateValue model a ha m c false ss
    have capped (ss : List (Smoothing n) × Int) :
        stateValue model a m ((c.index,true) :: ss.1,ss.2-c.sign.exponent) =
          smoothingWeight a c.sign true (model.appendSmoothing m (c.index,true)).1 *
            stateValue model a (model.appendSmoothing m (c.index,true)).2 ss := by
      rw [Int.sub_eq_add_neg]
      exact prepend_stateValue model a ha m c true ss
    simp only [straight,capped,sum_scale]

/-- Relate the rational trace, including one factor for the first circle,
to the defining Jones coefficients. -/
theorem rationalTrace_correct (model : Model n (Fin k)) (a : Rat) (ha : a ≠ 0)
    (w : BraidWord n) :
    TwoPassTrace.normalize a w * (rationalTrace model a w)[model.identity.val] =
      TwoPassTrace.loopValue a * evaluate a (ExactEvaluator.referencePolynomial ⟨n,w⟩) := by
  rw [rationalTrace_states model a ha,TwoPassTrace.evaluate_reference a ha,bracketStates_smoothingStates]
  rw [← Rat.mul_assoc, Rat.mul_comm (TwoPassTrace.loopValue a), Rat.mul_assoc]
  congr 1
  simp only [List.map_map,Function.comp_def,← sum_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro state _
  obtain ⟨ss,e⟩ := state
  simp only [stateValue,← model.componentCount_eq]
  have pos := ResolutionThreeRoutings.componentCount_positive (smoothingRows ss)
  have count : componentCount (smoothingRows ss) - 1 + 1 = componentCount (smoothingRows ss) := by omega
  have power : TwoPassTrace.loopValue a ^ componentCount (smoothingRows ss) =
      TwoPassTrace.loopValue a ^ (componentCount (smoothingRows ss) - 1) * TwoPassTrace.loopValue a := by
    rw [← Rat.pow_succ,count]
  rw [power]
  grind

/-- Unit Jones coefficients give the known one-circle value after the
writhe normalization in the rational trace. -/
theorem rationalTrace_of_unit (model : Model n (Fin k)) (a : Rat) (ha : a ≠ 0)
    (w : BraidWord n) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    TwoPassTrace.normalize a w * (rationalTrace model a w)[model.identity.val] =
      TwoPassTrace.loopValue a := by
  have evaluation : evaluate a (ExactEvaluator.referencePolynomial ⟨n,w⟩) = evaluate a [(0,1)] := by
    apply evaluate_congr
    intro e
    rw [ExactEvaluator.referencePolynomial_correct,unit]
    simp [coefficient,oneCoefficient]
  rw [rationalTrace_correct model a ha,evaluation]
  simp [evaluate,Rat.add_zero,Rat.mul_one]

end Jones.BoundaryMatchingTransfer
