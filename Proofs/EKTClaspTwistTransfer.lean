import Proofs.EKTClaspLaurentTransfer

/-!
# Two-channel transfer for a twist block

Repeated crossings at one gap of the clasp act on the two
Temperley–Lieb channels with the through and turnback weights. The
identity below is scaled by the loop value, so it requires no division.
-/

namespace Jones.EKT

open BoundaryMatchingTransfer SparseLaurent Lean.Grind

private abbrev State := Fin 14 → Rat

private def capAction (a : Rat) (i : Fin 3) (f : State) (m : Fin 14) : Rat :=
  let step := Strands4.model.appendSmoothing m (i,true)
  TwoPassTrace.loopValue a ^ step.1 * f step.2

private def crossingAction (a : Rat) (c : Crossing 3) (f : State) (m : Fin 14) : Rat :=
  a ^ c.sign.exponent * f m + a ^ (-c.sign.exponent) * capAction a c.index f m

private def transfer (a : Rat) (w : BraidWord 3) (f : State) : State :=
  match w with
  | [] => f
  | c :: tail => crossingAction a c (transfer a tail f)

private theorem transfer_linear (a : Rat) (w : BraidWord 3) (u v : Rat) (f g : State) (m : Fin 14) :
    transfer a w (fun x => u*f x + v*g x) m = u*transfer a w f m + v*transfer a w g m := by
  induction w generalizing m with
  | nil => rfl
  | cons c w ih =>
    simp only [transfer, crossingAction, capAction, ih]
    grind

private theorem transfer_scale (a : Rat) (w : BraidWord 3) (u : Rat) (f : State) (m : Fin 14) :
    transfer a w (fun x => u*f x) m = u*transfer a w f m := by
  simpa only [Rat.zero_mul, Rat.add_zero] using transfer_linear a w u 0 f (fun _ => 0) m

private theorem cap_twice (a : Rat) (i : Fin 3) (f : State) (m : Fin 14) :
    capAction a i (capAction a i f) m = TwoPassTrace.loopValue a * capAction a i f m := by
  have repeatCap : ∀ (x : Fin 14) (j : Fin 3),
      Strands4.model.appendSmoothing (Strands4.model.appendSmoothing x (j,true)).2 (j,true) =
        (1,(Strands4.model.appendSmoothing x (j,true)).2) := by decide +kernel
  simp only [capAction, repeatCap m i, Rat.pow_one]
  grind

/-- The through eigenvalue of a local crossing, multiplied over a twist block. -/
def throughTwistWeight (a : Rat) (signs : List Sign) : Rat :=
  (signs.map fun s => a ^ s.exponent).prod

/-- The turnback eigenvalue of a local crossing, multiplied over a twist block. -/
def turnbackTwistWeight (a : Rat) (signs : List Sign) : Rat :=
  (signs.map fun s => a ^ s.exponent + TwoPassTrace.loopValue a * a ^ (-s.exponent)).prod

/-- The braid word formed by the given sequence of signs at one gap. -/
def twistBlock (i : Fin 3) (signs : List Sign) : BraidWord 3 := signs.map fun s => ⟨i,s⟩

private theorem transfer_twist (a : Rat) (i : Fin 3) (signs : List Sign) (f : State) (m : Fin 14) :
    TwoPassTrace.loopValue a * transfer a (twistBlock i signs) f m =
      throughTwistWeight a signs * (TwoPassTrace.loopValue a * f m - capAction a i f m) +
        turnbackTwistWeight a signs * capAction a i f m := by
  induction signs generalizing m with
  | nil =>
    simp only [twistBlock, List.map_nil, transfer, throughTwistWeight, turnbackTwistWeight, List.prod_nil]
    grind
  | cons s tail ih =>
    let d := TwoPassTrace.loopValue a
    let step := Strands4.model.appendSmoothing m (i,true)
    let x := a ^ s.exponent
    let y := a ^ (-s.exponent)
    let z := d ^ step.1
    let rest := transfer a (twistBlock i tail) f
    have square : z * capAction a i f step.2 = d * capAction a i f m := cap_twice a i f m
    have cap : z * f step.2 = capAction a i f m := rfl
    change d * (x * rest m + y * (z * rest step.2)) =
      (x * throughTwistWeight a tail) * (d*f m - capAction a i f m) +
        ((x+d*y) * turnbackTwistWeight a tail) * capAction a i f m
    calc
      _ = x * (d * rest m) + y * (z * (d * rest step.2)) := by grind
      _ = _ := by
        change x * (d * transfer a (twistBlock i tail) f m) +
          y * (z * (d * transfer a (twistBlock i tail) f step.2)) = _
        rw [ih m, ih step.2]
        grind

/-- Evaluate the clasp pairing from a specified incoming matching. -/
def claspState (a : Rat) (w : BraidWord 3) (x y : BracketVector) (m : Fin 14) : Rat :=
  let xt := evaluate a x.through
  let xc := evaluate a x.capCup
  let yt := evaluate a y.through
  let yc := evaluate a y.capCup
  claspBasisEvaluationFrom a w false false m * xt * yt + claspBasisEvaluationFrom a w false true m * xt * yc +
    claspBasisEvaluationFrom a w true false m * xc * yt + claspBasisEvaluationFrom a w true true m * xc * yc

theorem claspState_cons (a : Rat) (c : Crossing 3) (word : BraidWord 3) (x y : BracketVector) (m : Fin 14) :
    claspState a (c :: word) x y m =
      let step := Strands4.model.appendSmoothing m (c.index,true)
      a ^ c.sign.exponent * claspState a word x y m +
        a ^ (-c.sign.exponent) * TwoPassTrace.loopValue a ^ step.1 * claspState a word x y step.2 := by
  simp only [claspState, claspBasisEvaluationFrom_cons]
  grind

private theorem transfer_claspState (a : Rat) (front tail : BraidWord 3) (x y : BracketVector) (m : Fin 14) :
    transfer a front (claspState a tail x y) m = claspState a (front ++ tail) x y m := by
  induction front generalizing m with
  | nil => rfl
  | cons c front ih =>
    simp only [transfer, crossingAction, capAction, ih, List.cons_append, claspState_cons]
    grind

/-- Evaluate the clasp with a fixed cap smoothing inserted at the specified gap. -/
def claspCapEvaluation (a : Rat) (front : BraidWord 3) (i : Fin 3) (tail : BraidWord 3)
    (x y : BracketVector) : Rat :=
  transfer a front (capAction a i (claspState a tail x y)) Strands4.model.identity

/-- Inserting a twist block at one gap changes the clasp bracket through
two scalar channels. The terms on the right involve the original clasp
and the clasp with a single fixed cap smoothing at that gap. -/
theorem claspEvaluation_twist (a : Rat) (front : BraidWord 3) (i : Fin 3) (signs : List Sign)
    (tail : BraidWord 3) (x y : BracketVector) :
    TwoPassTrace.loopValue a * claspEvaluation a (front ++ (twistBlock i signs ++ tail)) x y =
      throughTwistWeight a signs *
        (TwoPassTrace.loopValue a * claspEvaluation a (front ++ tail) x y - claspCapEvaluation a front i tail x y) +
      turnbackTwistWeight a signs * claspCapEvaluation a front i tail x y := by
  let d := TwoPassTrace.loopValue a
  let f := claspState a tail x y
  let g := capAction a i f
  let id := Strands4.model.identity
  have stateEq : (fun m => d * claspState a (twistBlock i signs ++ tail) x y m) =
      fun m => throughTwistWeight a signs * (d*f m + (-1)*g m) + turnbackTwistWeight a signs * g m := by
    funext m
    rw [← transfer_claspState]
    have ht := transfer_twist a i signs f m
    change d * transfer a (twistBlock i signs) f m = _
    rw [ht]
    change _ = throughTwistWeight a signs * (d*f m + (-1)*g m) + turnbackTwistWeight a signs * g m
    grind
  have h := congrArg (fun state => transfer a front state id) stateEq
  change transfer a front (fun m => d * claspState a (twistBlock i signs ++ tail) x y m) id =
    transfer a front (fun m => throughTwistWeight a signs * (d*f m + (-1)*g m) +
      turnbackTwistWeight a signs * g m) id at h
  rw [transfer_scale, transfer_claspState, transfer_linear, transfer_linear] at h
  have hFront : transfer a front f id = claspEvaluation a (front ++ tail) x y :=
    transfer_claspState a front tail x y id
  rw [hFront] at h
  change d * claspEvaluation a (front ++ (twistBlock i signs ++ tail)) x y = _ at h
  change d * claspEvaluation a (front ++ (twistBlock i signs ++ tail)) x y =
    throughTwistWeight a signs * (d * claspEvaluation a (front ++ tail) x y - transfer a front g id) +
      turnbackTwistWeight a signs * transfer a front g id
  grind

private theorem transfer_append (a : Rat) (front tail : BraidWord 3) (f : State) :
    transfer a (front ++ tail) f = transfer a front (transfer a tail f) := by
  induction front with
  | nil => rfl
  | cons c front ih => simp only [List.cons_append, transfer, ih]

private theorem transfer_linear_fun (a : Rat) (word : BraidWord 3) (u v : Rat) (f g : State) :
    transfer a word (fun m => u*f m + v*g m) = fun m => u*transfer a word f m + v*transfer a word g m :=
  funext (transfer_linear a word u v f g)

private theorem capAction_linear_fun (a : Rat) (i : Fin 3) (u v : Rat) (f g : State) :
    capAction a i (fun m => u*f m + v*g m) = fun m => u*capAction a i f m + v*capAction a i g m := by
  funext m
  simp only [capAction]
  grind

/-- Coefficient of the cap in a twist block after resolving it into the
identity and cap pairings. It is used at parameters with nonzero loop value. -/
def twistCapWeight (a : Rat) (signs : List Sign) : Rat :=
  (turnbackTwistWeight a signs - throughTwistWeight a signs) / TwoPassTrace.loopValue a

private theorem transfer_twist_resolve (a : Rat) (ha : TwoPassTrace.loopValue a ≠ 0)
    (i : Fin 3) (signs : List Sign) (f : State) :
    transfer a (twistBlock i signs) f =
      fun m => throughTwistWeight a signs*f m + twistCapWeight a signs*capAction a i f m := by
  funext m
  let d := TwoPassTrace.loopValue a
  have pair := transfer_twist a i signs f m
  have ratio : d*twistCapWeight a signs = turnbackTwistWeight a signs - throughTwistWeight a signs := by
    rw [twistCapWeight, Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm d,
      Rat.mul_assoc, Rat.mul_inv_cancel _ ha, Rat.mul_one]
  grind [Rat.mul_eq_zero]

/-- The clasp evaluation with two cap smoothings at known gaps. -/
def claspDoubleCapEvaluation (a : Rat) (front : BraidWord 3) (i : Fin 3) (middle : BraidWord 3)
    (j : Fin 3) (tail : BraidWord 3) (x y : BracketVector) : Rat :=
  transfer a front (capAction a i (transfer a middle (capAction a j (claspState a tail x y))))
    Strands4.model.identity

/-- Two independent twist blocks give a bilinear pairing in their respective
identity and cap coefficients. The four evaluations on the right involve
only the fixed crossings and the two optional cap smoothings. -/
theorem claspEvaluation_twoTwists (a : Rat) (ha : TwoPassTrace.loopValue a ≠ 0)
    (front : BraidWord 3) (i : Fin 3) (left : List Sign) (middle : BraidWord 3)
    (j : Fin 3) (right : List Sign) (tail : BraidWord 3) (x y : BracketVector) :
    claspEvaluation a (front ++ (twistBlock i left ++ (middle ++ (twistBlock j right ++ tail)))) x y =
      throughTwistWeight a left * throughTwistWeight a right * claspEvaluation a (front ++ (middle ++ tail)) x y +
      twistCapWeight a left * throughTwistWeight a right * claspCapEvaluation a front i (middle ++ tail) x y +
      throughTwistWeight a left * twistCapWeight a right * claspCapEvaluation a (front ++ middle) j tail x y +
      twistCapWeight a left * twistCapWeight a right * claspDoubleCapEvaluation a front i middle j tail x y := by
  let f := claspState a tail x y
  let id := Strands4.model.identity
  have withTail (word : BraidWord 3) :
      claspEvaluation a (word ++ tail) x y = transfer a word f id :=
    (transfer_claspState a word tail x y id).symm
  have joining :
      (front ++ (twistBlock i left ++ (middle ++ (twistBlock j right ++ tail)))) =
        (front ++ (twistBlock i left ++ (middle ++ twistBlock j right))) ++ tail := by
    simp only [List.append_assoc]
  rw [joining, withTail, ← List.append_assoc front middle tail, withTail]
  unfold claspDoubleCapEvaluation claspCapEvaluation
  have rest : claspState a (middle ++ tail) x y = transfer a middle f := by
    funext m
    exact (transfer_claspState a middle tail x y m).symm
  rw [rest]
  simp only [transfer_append, transfer_twist_resolve a ha, transfer_linear_fun, capAction_linear_fun]
  grind

private def twistProjector (a : Rat) (i : Fin 3) : Bool → State → State
  | false, f => fun m => f m - (TwoPassTrace.loopValue a)⁻¹ * capAction a i f m
  | true, f => fun m => (TwoPassTrace.loopValue a)⁻¹ * capAction a i f m

private theorem twistProjector_linear (a : Rat) (i : Fin 3) (channel : Bool) (u v : Rat) (f g : State) :
    twistProjector a i channel (fun m => u*f m + v*g m) =
      fun m => u*twistProjector a i channel f m + v*twistProjector a i channel g m := by
  cases channel <;> simp only [twistProjector, capAction_linear_fun] <;> funext m <;> grind

private theorem transfer_twist_channels (a : Rat) (ha : TwoPassTrace.loopValue a ≠ 0)
    (i : Fin 3) (signs : List Sign) (f : State) :
    transfer a (twistBlock i signs) f = fun m =>
      throughTwistWeight a signs * twistProjector a i false f m +
        turnbackTwistWeight a signs * twistProjector a i true f m := by
  rw [transfer_twist_resolve a ha]
  funext m
  simp only [twistProjector, twistCapWeight, Rat.div_def]
  grind

/-- Contract a twist channel with its through and turnback weights. -/
def twistChannelSum (a : Rat) (signs : List Sign) (channel : Bool → Rat) : Rat :=
  throughTwistWeight a signs * channel false + turnbackTwistWeight a signs * channel true

/-- The clasp pairing for a specified choice of three spectral projectors.
The false channel is through and the true channel is turnback. -/
def claspTripleProjector (a : Rat) (front : BraidWord 3) (i : Fin 3) (between : BraidWord 3)
    (j : Fin 3) (following : BraidWord 3) (k : Fin 3) (tail : BraidWord 3) (x y : BracketVector)
    (p q r : Bool) : Rat :=
  transfer a front (twistProjector a i p (transfer a between
    (twistProjector a j q (transfer a following (twistProjector a k r (claspState a tail x y))))))
    Strands4.model.identity

/-- Three twist blocks give a trilinear pairing in the spectral channel weights. -/
theorem claspEvaluation_threeTwists (a : Rat) (ha : TwoPassTrace.loopValue a ≠ 0)
    (front : BraidWord 3) (i : Fin 3) (left : List Sign) (between : BraidWord 3)
    (j : Fin 3) (middle : List Sign) (following : BraidWord 3) (k : Fin 3) (right : List Sign)
    (tail : BraidWord 3) (x y : BracketVector) :
    claspEvaluation a (front ++ (twistBlock i left ++ (between ++
      (twistBlock j middle ++ (following ++ (twistBlock k right ++ tail)))))) x y =
      twistChannelSum a left (fun p => twistChannelSum a middle (fun q => twistChannelSum a right (fun r =>
        claspTripleProjector a front i between j following k tail x y p q r))) := by
  let word := front ++ (twistBlock i left ++ (between ++ (twistBlock j middle ++ (following ++ twistBlock k right))))
  have appendTail : front ++ (twistBlock i left ++ (between ++
      (twistBlock j middle ++ (following ++ (twistBlock k right ++ tail))))) = word ++ tail := by
    simp only [word, List.append_assoc]
  rw [appendTail]
  change claspState a (word ++ tail) x y Strands4.model.identity = _
  rw [← transfer_claspState]
  simp only [word, transfer_append, transfer_twist_channels a ha, transfer_linear_fun, twistProjector_linear,
    twistChannelSum, claspTripleProjector]

private def evaluateState (a : Rat) (polys : Array Polynomial) : State :=
  fun m => evaluate a polys[m.val]!

private theorem evaluate_laurentTransfer (a : Rat) (ha : a ≠ 0) (word : BraidWord 3)
    (polys : Array Polynomial) :
    evaluateState a (claspLaurentTransfer word polys) = transfer a word (evaluateState a polys) := by
  have pointwise (m : Fin 14) :
      evaluate a (claspLaurentTransfer word polys)[m.val]! = transfer a word (evaluateState a polys) m := by
    induction word generalizing m with
    | nil => rfl
    | cons c word ih =>
      simp only [claspLaurentTransfer_cons, evaluate_addShift _ ha, evaluate_timesLoopPower _ ha,
        transfer, crossingAction, capAction, ih, show evaluate a [] = 0 from rfl, Rat.zero_add,
        Rat.intCast_one, Rat.one_mul]
  exact funext pointwise

private def projectorNumerator (i : Fin 3) (channel : Bool) (polys : Array Polynomial) :
    Array Polynomial := Array.ofFn fun (m : Fin 14) =>
  let step := Strands4.model.appendSmoothing m (i,true)
  let cap := timesLoopPower polys[step.2.val]! step.1
  if channel then cap else addShift (timesLoop polys[m.val]!) cap 0 (-1)

private theorem evaluate_projectorNumerator (a : Rat) (ha : a ≠ 0)
    (hd : TwoPassTrace.loopValue a ≠ 0) (i : Fin 3) (channel : Bool) (polys : Array Polynomial) :
    evaluateState a (projectorNumerator i channel polys) =
      fun m => TwoPassTrace.loopValue a * twistProjector a i channel (evaluateState a polys) m := by
  funext m
  have lookup (f : Fin 14 → Polynomial) :
      (Array.ofFn f)[m.val]! = f m := by
    rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]
  have cancel := Rat.mul_inv_cancel _ hd
  cases channel <;>
    simp only [evaluateState, projectorNumerator, lookup, Bool.false_eq_true,
      ite_false, ite_true, twistProjector, capAction, evaluate_addShift _ ha, evaluate_timesLoopPower _ ha,
      show ∀ p : Polynomial, evaluate a (timesLoop p) = TwoPassTrace.loopValue a * evaluate a p from
        fun p => by simpa only [timesLoopPower, Rat.pow_one] using evaluate_timesLoopPower a ha p 1,
      Rat.zpow_zero, Rat.intCast_neg, Rat.intCast_one] <;> grind

private theorem twistProjector_scale (a : Rat) (i : Fin 3) (channel : Bool) (s : Rat) (f : State) :
    twistProjector a i channel (fun m => s*f m) =
      fun m => s*twistProjector a i channel f m := by
  cases channel <;> funext m <;> simp only [twistProjector, capAction] <;> grind

/-- Multiply each of the three spectral projectors by one loop factor.
The eight resulting Laurent polynomials are independent of the twist lengths. -/
def claspTripleLaurent (front : BraidWord 3) (i : Fin 3) (between : BraidWord 3)
    (j : Fin 3) (following : BraidWord 3) (k : Fin 3) (tail : BraidWord 3) (x y : BracketVector)
    (p q r : Bool) : Polynomial :=
  let terminal := Array.ofFn (claspBracketFastFrom tail x y)
  let afterRight := claspLaurentTransfer following (projectorNumerator k r terminal)
  let afterMiddle := claspLaurentTransfer between (projectorNumerator j q afterRight)
  let result := claspLaurentTransfer front (projectorNumerator i p afterMiddle)
  result[Strands4.model.identity.val]!

theorem evaluate_claspTripleLaurent (a : Rat) (ha : a ≠ 0) (hd : TwoPassTrace.loopValue a ≠ 0)
    (front : BraidWord 3) (i : Fin 3) (between : BraidWord 3) (j : Fin 3)
    (following : BraidWord 3) (k : Fin 3) (tail : BraidWord 3) (x y : BracketVector)
    (p q r : Bool) :
    evaluate a (claspTripleLaurent front i between j following k tail x y p q r) =
      TwoPassTrace.loopValue a ^ 3 * claspTripleProjector a front i between j following k tail x y p q r := by
  have start : evaluateState a (Array.ofFn (claspBracketFastFrom tail x y)) = claspState a tail x y := by
    funext m
    have lookup : (Array.ofFn (claspBracketFastFrom tail x y))[m.val]! = claspBracketFastFrom tail x y m := by
      rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]
    simp only [evaluateState, lookup, evaluate_claspBracketFastFrom _ ha, claspState]
  change evaluateState a _ Strands4.model.identity = _
  simp only [evaluate_laurentTransfer _ ha, evaluate_projectorNumerator _ ha hd, start,
    funext (transfer_scale a _ _ _), twistProjector_scale, claspTripleProjector, Rat.pow_succ, Rat.pow_zero]
  grind

end Jones.EKT
