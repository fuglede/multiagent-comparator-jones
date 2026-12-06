import Proofs.BarNatanLocalAlgebra

/-! The integer local identity relating the basepoint connecting
coefficient to the first Bar–Natan correction. The marked label is X,
and the lift of the quotient uses the marked label 1. -/

namespace Jones.Khovanov.BasepointSaddle

open FourTailFaces BarNatanLocalAlgebra

private def asInt (b : Bool) : Int := if b then 1 else 0

/-- Replace X by 1 on an unmarked circle. -/
def raiseLabel (source target : Bool) : Int := asInt (source && !target)

def ordinaryMerge (left right target : Bool) : Int :=
  asInt (saddleRule false left right target target)

def ordinarySplit (source left right : Bool) : Int :=
  asInt (saddleRule true source source left right)

def integralMergeCorrection (left right target : Bool) : Int :=
  asInt (mergeCorrection left right target)

def integralSplitCorrection (source left right : Bool) : Int :=
  -asInt (splitCorrection source left right)

/-- The marked lift is carried through an unmarked merge. Its connecting
coefficient is zero, so twice the correction cancels the commutator. -/
theorem unmarked_merge (left right target : Bool) :
    2 * integralMergeCorrection left right target +
      ordinaryMerge left right true * raiseLabel true target -
      raiseLabel left false * ordinaryMerge false right target -
      raiseLabel right false * ordinaryMerge left false target = 0 := by
  cases left <;> cases right <;> cases target <;> decide

/-- In the unmarked split the signed correction is the negative
coefficient of the term with two labels 1. -/
theorem unmarked_split (source left right : Bool) :
    2 * integralSplitCorrection source left right +
      ordinarySplit source true right * raiseLabel true left +
      ordinarySplit source left true * raiseLabel true right -
      raiseLabel source false * ordinarySplit false left right = 0 := by
  cases source <;> cases left <;> cases right <;> decide

/-- At a marked merge the input lift has label 1 at the marked circle.
The nonzero connecting coefficients are the terms with output label X. -/
theorem marked_merge (free : Bool) :
    (2 * integralMergeCorrection true free true -
      raiseLabel free false * ordinaryMerge true false true = ordinaryMerge false free true) ∧
    (2 * integralMergeCorrection free true true -
      raiseLabel free false * ordinaryMerge false true true = ordinaryMerge free false true) := by
  cases free <;> decide

/-- At a marked split the correction is zero. Lowering the free output
from X to 1 gives the connecting coefficient for either marked output. -/
theorem marked_split (free : Bool) :
    (2 * integralSplitCorrection true true free +
      ordinarySplit true true true * raiseLabel true free = ordinarySplit false true free) ∧
    (2 * integralSplitCorrection true free true +
      ordinarySplit true true true * raiseLabel true free = ordinarySplit false free true) := by
  cases free <;> decide

/-- Modulo two the signed integer corrections give the local Boolean rules. -/
theorem corrections_mod_two (a b c : Bool) :
    ((integralMergeCorrection a b c % 2 == 1) = mergeCorrection a b c) ∧
    ((integralSplitCorrection a b c % 2 == 1) = splitCorrection a b c) := by
  cases a <;> cases b <;> cases c <;> decide

def circleLabels : List Bool := [false, true]

def twoCircleLabels : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- Replace one of the two X labels by 1. -/
def raisePair (source target : Bool × Bool) : Int :=
  raiseLabel source.1 target.1 * asInt (source.2 == target.2) +
    asInt (source.1 == target.1) * raiseLabel source.2 target.2

/-- The unmarked merge identity in matrix form, using both incident labels. -/
theorem unmarked_merge_incident (a : Bool × Bool) (b : Bool) :
    0 = 2 * integralMergeCorrection a.1 a.2 b +
      (circleLabels.map fun t => raiseLabel t b * ordinaryMerge a.1 a.2 t).sum -
      (twoCircleLabels.map fun s => ordinaryMerge s.1 s.2 b * raisePair a s).sum := by
  obtain ⟨left, right⟩ := a
  cases left <;> cases right <;> cases b <;> decide

/-- The unmarked split identity in matrix form, using both incident labels. -/
theorem unmarked_split_incident (a : Bool) (b : Bool × Bool) :
    0 = 2 * integralSplitCorrection a b.1 b.2 +
      (twoCircleLabels.map fun t => raisePair t b * ordinarySplit a t.1 t.2).sum -
      (circleLabels.map fun s => ordinarySplit s b.1 b.2 * raiseLabel a s).sum := by
  obtain ⟨left, right⟩ := b
  cases a <;> cases left <;> cases right <;> decide

/-- A marked merge has a single free input label and no free output. -/
theorem marked_merge_incident (markLeft a : Bool) :
    let m (marked free : Bool) := if markLeft then ordinaryMerge marked free true else ordinaryMerge free marked true
    let k (free : Bool) := if markLeft then integralMergeCorrection true free true else integralMergeCorrection free true true
    m false a = 2 * k a - (circleLabels.map fun s => m true s * raiseLabel a s).sum := by
  cases markLeft <;> cases a <;> decide

/-- A marked split has no free input label and a single free output. -/
theorem marked_split_incident (markLeft b : Bool) :
    let s (marked free : Bool) := if markLeft then ordinarySplit marked true free else ordinarySplit marked free true
    let k (free : Bool) := if markLeft then integralSplitCorrection true true free else integralSplitCorrection true free true
    s false b = 2 * k b + (circleLabels.map fun t => raiseLabel t b * s true t).sum := by
  cases markLeft <;> cases b <;> decide

private theorem sum_add_map (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem mul_sum_map (xs : List α) (a : Int) (f : α → Int) :
    a * (xs.map f).sum = (xs.map fun x => a * f x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]

private theorem sum_map_mul (xs : List α) (a : Int) (f : α → Int) :
    (xs.map f).sum * a = (xs.map fun x => f x * a).sum := by
  simp only [Int.mul_comm _ a, mul_sum_map]

private theorem sum_sub_map (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    change 0 = (ys.map fun _ => (0 : Int)).sum
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons, List.sum_cons, Int.zero_add] using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, sum_add_map]

/-- Apply a local saddle matrix to the incident labels, holding the
labels of the passive circles fixed. -/
def onIncident (inputs : List α) (matrix : α → β → Int)
    (v : α → γ → Int) (b : β) (label : γ) : Int :=
  (inputs.map fun a => matrix a b * v a label).sum

/-- Apply a label replacement to the passive circles, holding the
incident labels fixed. -/
def onPassive (inputs : List γ) (matrix : γ → δ → Int)
    (v : α → γ → Int) (a : α) (label : δ) : Int :=
  (inputs.map fun p => matrix p label * v a p).sum

/-- A replacement on the passive circles commutes with the incident
saddle. Its two contributions to the commutator cancel. -/
theorem onIncident_onPassive (incident : List α) (passive : List γ)
    (saddle : α → β → Int) (replace : γ → δ → Int) (v : α → γ → Int) :
    onIncident incident saddle (onPassive passive replace v) =
      onPassive passive replace (onIncident incident saddle v) := by
  funext b label
  simp only [onIncident, onPassive, mul_sum_map]
  rw [sum_swap incident passive]
  simp only [Int.mul_left_comm]

/-- The matrix of a composite incident map is the contracted product
of its two local matrices. -/
theorem onIncident_comp (sources : List α) (middle : List β)
    (first : α → β → Int) (second : β → γ → Int) (v : α → δ → Int) :
    onIncident middle second (onIncident sources first v) =
      onIncident sources (fun a c => (middle.map fun b => second b c * first a b).sum) v := by
  funext c label
  simp only [onIncident, mul_sum_map, sum_map_mul, Int.mul_assoc]
  exact sum_swap middle sources _

/-- An incident identity between the connecting map, twice the correction,
and the commutator extends to all passive labelings. -/
theorem identity_with_passive (sources : List α) (targets : List β) (passive : List γ)
    (ordinary correction connecting : α → β → Int)
    (raiseSource : α → α → Int) (raiseTarget : β → β → Int)
    (raisePassive : γ → γ → Int)
    (coefficientIdentity : ∀ a b, connecting a b = 2 * correction a b +
      (targets.map fun t => raiseTarget t b * ordinary a t).sum -
      (sources.map fun s => ordinary s b * raiseSource a s).sum)
    (v : α → γ → Int) (b : β) (label : γ) :
    onIncident sources connecting v b label =
      2 * onIncident sources correction v b label +
      (onIncident targets raiseTarget (onIncident sources ordinary v) b label +
        onPassive passive raisePassive (onIncident sources ordinary v) b label) -
      onIncident sources ordinary
        (fun a p => onIncident sources raiseSource v a p + onPassive passive raisePassive v a p) b label := by
  have localEq : onIncident sources connecting v b label =
    2 * onIncident sources correction v b label +
      onIncident targets raiseTarget (onIncident sources ordinary v) b label -
      onIncident sources ordinary (onIncident sources raiseSource v) b label := by
    rw [onIncident_comp sources targets, onIncident_comp sources sources]
    simp only [onIncident, coefficientIdentity, mul_sum_map, Int.sub_mul, Int.add_mul,
      Int.mul_assoc, sum_sub_map, sum_add_map]
  have split : onIncident sources ordinary
        (fun a p => onIncident sources raiseSource v a p + onPassive passive raisePassive v a p) b label =
      onIncident sources ordinary (onIncident sources raiseSource v) b label +
        onIncident sources ordinary (onPassive passive raisePassive v) b label := by
    simp only [onIncident, Int.mul_add, sum_add_map]
  rw [split, onIncident_onPassive sources passive]
  omega

/-- The connecting identity survives multiplying each edge by its cube
sign and summing the edge contributions. -/
theorem sum_signed_identities (edges : List α) (sign ordinaryCorrection connecting after before : α → Int)
    (edgeIdentity : ∀ i, connecting i = 2 * ordinaryCorrection i + after i - before i) :
    (edges.map fun i => sign i * connecting i).sum =
      2 * (edges.map fun i => sign i * ordinaryCorrection i).sum +
      (edges.map fun i => sign i * after i).sum -
      (edges.map fun i => sign i * before i).sum := by
  simp only [edgeIdentity, Int.mul_sub, Int.mul_add, Int.mul_left_comm _ 2, sum_sub_map, sum_add_map, mul_sum_map]

/-- On integer lifts of mod-two cycles, divide the unreduced commutator
identity by two. The halved differentials are the lifts used to compute
the first Bockstein. -/
theorem first_bockstein_on_lifts
    (d raise correction : (α → Int) → α → Int)
    (commutator : ∀ z i, d (raise z) i = raise (d z) i + 2 * correction z i)
    (raiseTwice : ∀ z i, raise (fun j => 2 * z j) i = 2 * raise z i)
    (z halfDz halfRaisedDz : α → Int)
    (lift : d z = fun i => 2 * halfDz i)
    (raisedLift : d (raise z) = fun i => 2 * halfRaisedDz i)
    (i : α) : halfRaisedDz i = raise halfDz i + correction z i := by
  have identity := commutator z i
  rw [raisedLift, lift, raiseTwice] at identity
  change 2 * halfRaisedDz i = 2 * raise halfDz i + 2 * correction z i at identity
  omega

end Jones.Khovanov.BasepointSaddle
