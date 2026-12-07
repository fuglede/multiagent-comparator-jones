import Statement
import Init.Data.Rat.Lemmas

/-!
# An abstract filtered model for reduced Jones cancellation

The same rational bigraded space admits a Lee-compatible differential with
terminal rank one and an instanton-compatible differential with terminal rank
five. This models the filtration and rank constraints on a putative knot
without asserting that any knot realizes the model.
-/

namespace Jones.Khovanov.InstantonModel

inductive Generator
  | unit
  | lower0 | lower1 | lower2 | lower3
  | upper0 | upper1 | upper2 | upper3
  deriving DecidableEq

def generators : List Generator :=
  [.unit, .lower0, .lower1, .lower2, .lower3, .upper0, .upper1, .upper2, .upper3]

theorem generators_nodup : generators.Nodup := by decide

theorem mem_generators (g : Generator) : g ∈ generators := by
  cases g <;> decide

/-- Bidegrees in the reduced convention with the unknot generator at `(0,0)`. -/
def degree : Generator → Int × Int
  | .unit => (0, 0)
  | .lower0 => (2, 4)
  | .lower1 => (3, 4)
  | .lower2 => (4, 4)
  | .lower3 => (5, 4)
  | .upper0 => (3, 6)
  | .upper1 => (4, 6)
  | .upper2 => (5, 6)
  | .upper3 => (6, 6)

def eulerCoefficient (j : Int) : Int :=
  (generators.map fun g =>
    let (i, q) := degree g
    if j = q then (if i % 2 = 0 then 1 else -1) else 0).sum

theorem eulerCoefficient_eq_one (j : Int) : eulerCoefficient j = oneCoefficient j := by
  simp [eulerCoefficient, generators, degree, oneCoefficient]
  split <;> split <;> omega

theorem quantum_degrees_even (g : Generator) : (degree g).2 % 2 = 0 := by
  cases g <;> decide

inductive Model where
  | lee
  | instanton

/-- Each nonzero differential sends a basis element to its successor. -/
def successor : Model → Generator → Option Generator
  | .lee, .lower0 => some .upper0
  | .lee, .lower1 => some .upper1
  | .lee, .lower2 => some .upper2
  | .lee, .lower3 => some .upper3
  | .instanton, .lower0 => some .upper2
  | .instanton, .lower1 => some .upper3
  | _, _ => none

def predecessor : Model → Generator → Option Generator
  | .lee, .upper0 => some .lower0
  | .lee, .upper1 => some .lower1
  | .lee, .upper2 => some .lower2
  | .lee, .upper3 => some .lower3
  | .instanton, .upper2 => some .lower0
  | .instanton, .upper3 => some .lower1
  | _, _ => none

theorem predecessor_eq_some_iff (m : Model) (g g' : Generator) :
    predecessor m g' = some g ↔ successor m g = some g' := by
  cases m <;> cases g <;> cases g' <;> decide

def gradingChange (g g' : Generator) : Int × Int :=
  ((degree g').1 - (degree g).1, (degree g').2 - (degree g).2)

theorem lee_gradingChange (g g' : Generator) (h : successor .lee g = some g') :
    gradingChange g g' = (1, 2) := by
  cases g <;> cases g' <;> (first | contradiction | decide)

theorem instanton_gradingChange (g g' : Generator) (h : successor .instanton g = some g') :
    gradingChange g g' = (3, 2) := by
  cases g <;> cases g' <;> (first | contradiction | decide)

/-- The nonzero arrows raise both filtrations. Their degree in the
instanton `ℤ/4` grading is `-1` and they satisfy `Δj - Δi ≥ -1`. -/
theorem instanton_filtration_constraints (g g' : Generator)
    (h : successor .instanton g = some g') :
    let (di, dj) := gradingChange g g'
    1 ≤ di ∧ 2 ≤ dj ∧ -1 ≤ dj - di ∧ (dj - di) % 4 = 3 := by
  rw [instanton_gradingChange g g' h]
  decide

abbrev Vector := Generator → Rat

/-- Apply the differential to rational coordinates. The only possible
nonzero input at any output coordinate is its predecessor. -/
def differential (m : Model) (v : Vector) (g : Generator) : Rat :=
  (predecessor m g).elim 0 v

def contractingHomotopy (m : Model) (v : Vector) (g : Generator) : Rat :=
  (successor m g).elim 0 v

def survives (m : Model) (g : Generator) : Bool :=
  (predecessor m g).isNone && (successor m g).isNone

def projection (m : Model) (v : Vector) (g : Generator) : Rat :=
  if survives m g then v g else 0

theorem differential_add (m : Model) (v w : Vector) (g : Generator) :
    differential m (fun b => v b + w b) g = differential m v g + differential m w g := by
  unfold differential
  cases predecessor m g <;> simp [Rat.zero_add]

theorem differential_scale (m : Model) (a : Rat) (v : Vector) (g : Generator) :
    differential m (fun b => a * v b) g = a * differential m v g := by
  unfold differential
  cases predecessor m g <;> simp [Rat.mul_zero]

theorem differential_squared (m : Model) (v : Vector) (g : Generator) :
    differential m (differential m v) g = 0 := by
  cases m <;> cases g <;> rfl

theorem differential_projection (m : Model) (v : Vector) (g : Generator) :
    differential m (projection m v) g = 0 := by
  cases m <;> cases g <;> rfl

theorem projection_differential (m : Model) (v : Vector) (g : Generator) :
    projection m (differential m v) g = 0 := by
  cases m <;> cases g <;> rfl

/-- The surviving coordinates represent homology. The displayed homotopy
contracts all other coordinates and identifies the homology with their
complement for either differential. -/
theorem contraction (m : Model) (v : Vector) (g : Generator) :
    differential m (contractingHomotopy m v) g +
      contractingHomotopy m (differential m v) g +
      projection m v g = v g := by
  cases m <;> cases g <;>
    simp [differential, contractingHomotopy, projection, survives, predecessor, successor,
      Rat.zero_add, Rat.add_zero]

theorem lee_survivors : generators.filter (survives .lee) = [.unit] := by decide

theorem instanton_survivors :
    generators.filter (survives .instanton) =
      [.unit, .lower2, .lower3, .upper0, .upper1] := by decide

end Jones.Khovanov.InstantonModel
