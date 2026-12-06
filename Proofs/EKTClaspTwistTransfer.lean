import Proofs.EKTHopfClasp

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

private def claspState (a : Rat) (w : BraidWord 3) (x y : BracketVector) (m : Fin 14) : Rat :=
  let xt := evaluate a x.through
  let xc := evaluate a x.capCup
  let yt := evaluate a y.through
  let yc := evaluate a y.capCup
  claspBasisEvaluationFrom a w false false m * xt * yt + claspBasisEvaluationFrom a w false true m * xt * yc +
    claspBasisEvaluationFrom a w true false m * xc * yt + claspBasisEvaluationFrom a w true true m * xc * yc

private theorem transfer_claspState (a : Rat) (front tail : BraidWord 3) (x y : BracketVector) (m : Fin 14) :
    transfer a front (claspState a tail x y) m = claspState a (front ++ tail) x y m := by
  induction front generalizing m with
  | nil => rfl
  | cons c front ih =>
    simp only [transfer, crossingAction, capAction, ih, List.cons_append, claspState, claspBasisEvaluationFrom_cons]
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

end Jones.EKT
