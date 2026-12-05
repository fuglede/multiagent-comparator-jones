import Init.Data.Rat.Lemmas
import Proofs.KhovanovEuler

/-!
# The reduced closure of one and two positive crossings

The first coordinate belongs to the first tangle. The last two coordinates belong
to the second tangle. A zero is the vertical resolution, and a one is cap and cup.
Labels list only the unmarked circles, in order from top to bottom where there
are two internal circles.
-/

namespace Jones.Khovanov.TangleTrefoil

abbrev State := Bool × Bool × Bool

def states : List State :=
  [(false, false, false), (true, false, false), (false, true, false), (false, false, true),
   (true, true, false), (true, false, true), (false, true, true), (true, true, true)]

def height : State → Nat
  | (a, b, c) => a.toNat + b.toNat + c.toNat

def smoothing (b : Bool) : Fin 1 × Routing := (0, if b then .capCup else .vertical)

def rows : State → List (Fin 1 × Routing)
  | (a, b, c) => [smoothing a, smoothing b, smoothing c]

def braid : Braid := ⟨1, List.replicate 3 ⟨0, .positive⟩⟩

theorem braid_isKnot : IsKnot braid := by
  unfold IsKnot
  decide

theorem circleCount (state : State) :
    componentCount (rows state) = if height state = 0 then 2 else height state := by
  rcases state with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

inductive Label where
  | one
  | x
  deriving DecidableEq

open Label

def labelDegree : Label → Int
  | one => 1
  | x => -1

/-- Multiplication and comultiplication in the ordinary even Frobenius algebra. -/
def multiply : Label → Label → Option Label
  | one, a | a, one => some a
  | x, x => none

def comultiply : Label → List (Label × Label)
  | one => [(one, x), (x, one)]
  | x => [(x, x)]

def labelings : Nat → List (List Label)
  | 0 => [[]]
  | n + 1 => [one, x].flatMap fun label => (labelings n).map (label :: ·)

abbrev Generator := State × List Label

def basis : List Generator :=
  states.flatMap fun s => (labelings (componentCount (rows s) - 1)).map fun l => (s, l)

/-- The marked label is X and contributes degree zero after the reduction shift.
All crossings are positive, so i is the height and the quantum shift is i + 3. -/
def degree (g : Generator) : Int × Int :=
  let i : Int := height g.1
  (i, i + 3 + (g.2.map labelDegree).sum)

/-- A 0-to-1 step records its target and its cube sign in the chosen ordering. -/
def edge : State → Fin 3 → Option (State × Int)
  | (a, b, c), 0 => if a then none else some ((true, b, c), 1)
  | (a, b, c), 1 => if b then none else some ((a, true, c), if a then -1 else 1)
  | (a, b, c), _ =>
    if c then none else some ((a, b, true), if a = b then 1 else -1)

/-- The unsigned saddle images on the unmarked labels.
At height zero the marked circle merges with the free circle. At height one
it splits off a free circle. At height two, changing the middle crossing in
101 splits the internal circle. The other two edges split the marked circle. -/
def saddle (source : Generator) (coordinate : Fin 3) : List (List Label) :=
  match height source.1, source.2 with
  | 0, [a] => if multiply x a = some x then [[]] else []
  | 1, [] => (comultiply x).map fun (_, b) => [b]
  | 2, [a] =>
    if coordinate = 1 then
      (comultiply a).map fun (b, c) => [b, c]
    else
      (comultiply x).map fun (_, b) => if coordinate = 0 then [b, a] else [a, b]
  | _, _ => []

/-- A matrix entry of the closed reduced cube in the resolution basis. -/
def entry (source target : Generator) : Int :=
  ((List.finRange 3).map fun coordinate =>
    match edge source.1 coordinate with
    | none => 0
    | some (s, sign) =>
      if s = target.1 then sign * (saddle source coordinate).count target.2 else 0).sum

theorem entry_bidegree :
    ∀ a ∈ basis, ∀ b ∈ basis, entry a b ≠ 0 →
      (degree b).1 = (degree a).1 + 1 ∧ (degree b).2 = (degree a).2 := by decide

def quantumBasis (q : Int) : List Generator :=
  basis.filter fun g => (degree g).2 == q

/-- At q-degree four there is exactly one label at each cube vertex. -/
def fourGenerator (s : State) : Generator :=
  (s, if height s = 0 then [one] else List.replicate (height s - 1) x)

def sixSource : Fin 3 → Generator
  | 0 => ((true, true, false), [one])
  | 1 => ((true, false, true), [one])
  | _ => ((false, true, true), [one])

def sixTarget : Fin 2 → Generator
  | 0 => ((true, true, true), [one, x])
  | _ => ((true, true, true), [x, one])

theorem quantumBasis_two :
    quantumBasis 2 = [((false, false, false), [x])] := by decide

theorem quantumBasis_four : quantumBasis 4 = states.map fourGenerator := by decide

theorem quantumBasis_six :
    quantumBasis 6 = (List.finRange 3).map sixSource ++ (List.finRange 2).map sixTarget := by
  decide

theorem quantumBasis_eight :
    quantumBasis 8 = [((true, true, true), [one, one])] := by decide

theorem degrees :
    basis.map degree = [(0, 4), (0, 2), (1, 4), (1, 4), (1, 4),
      (2, 6), (2, 4), (2, 6), (2, 4), (2, 6), (2, 4),
      (3, 8), (3, 6), (3, 6), (3, 4)] := by decide

def closureEulerCoefficient (q : Int) : Int :=
  ((basis.map degree).map fun (i, j) => if q = j then paritySign i else 0).sum

theorem closureEulerCoefficient_eq (q : Int) :
    closureEulerCoefficient q =
      oneCoefficient (q - 2) + oneCoefficient (q - 6) - oneCoefficient (q - 8) := by
  simp [closureEulerCoefficient, degrees, paritySign, oneCoefficient,
    show ∀ k : Int, q - k = 0 ↔ q = k by intro k; omega]
  split <;> split <;> split <;> split <;> omega

/-- The state-sum coefficient of this closure agrees with the Euler coefficient
of the glued reduced cube after substituting q = −A⁻². -/
theorem jonesCoefficient_eq_closureEuler (q : Int) :
    jonesCoefficient braid (-2 * q) = paritySign q * closureEulerCoefficient q := by
  rw [jonesCoefficient_at_quantumDegree, closureEulerCoefficient_eq]
  congr 1
  change ([
    1 * labelCoefficient 1 (q - 3),
    -1 * labelCoefficient 0 (q - 4),
    -1 * labelCoefficient 0 (q - 4),
    1 * labelCoefficient 1 (q - 5),
    -1 * labelCoefficient 0 (q - 4),
    1 * labelCoefficient 1 (q - 5),
    1 * labelCoefficient 1 (q - 5),
    -1 * labelCoefficient 2 (q - 6)] : List Int).sum = _
  simp [labelCoefficient, Int.sub_eq_add_neg, Int.add_assoc]
  omega

/-- The two-crossing cube in the second tangle, with the usual edge signs. -/
def tailDifferential (x : Bool × Bool → Rat) : Bool × Bool → Rat
  | (false, false) => 0
  | (true, false) | (false, true) => x (false, false)
  | (true, true) => x (false, true) - x (true, false)

private theorem tailDifferential_zero : tailDifferential (fun _ => 0) = fun _ => 0 := by
  funext p
  rcases p with ⟨b, c⟩
  cases b <;> cases c <;> simp [tailDifferential, Rat.sub_self]

private theorem tailDifferential_squared (x : Bool × Bool → Rat) :
    tailDifferential (tailDifferential x) = fun _ => 0 := by
  funext p
  rcases p with ⟨b, c⟩
  cases b <;> cases c <;> simp [tailDifferential, Rat.sub_self]

private theorem tailDifferential_sub (x y : Bool × Bool → Rat) :
    tailDifferential (fun p => x p - y p) =
      fun p => tailDifferential x p - tailDifferential y p := by
  funext p
  rcases p with ⟨b, c⟩
  cases b <;> cases c <;>
    simp [tailDifferential, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_comm,
      Rat.add_left_comm, Rat.add_zero]

def slice (x : State → Rat) (a : Bool) : Bool × Bool → Rat := fun (b, c) => x (a, b, c)

/-- In q-degree four every smoothing edge has coefficient equal to its cube sign.
The totalization of the two tangles puts a minus sign on the second tangle
differential when the first coordinate is one. -/
def fourDifferential (x : State → Rat) : State → Rat
  | (false, b, c) => tailDifferential (slice x false) (b, c)
  | (true, b, c) => x (false, b, c) - tailDifferential (slice x true) (b, c)

theorem four_matrix_entry (s t : State) :
    (entry (fourGenerator s) (fourGenerator t) : Rat) =
      fourDifferential (fun u => if u = s then 1 else 0) t := by
  rcases s with ⟨a, b, c⟩
  rcases t with ⟨u, v, w⟩
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> decide +kernel

theorem four_differential_squared (x : State → Rat) :
    fourDifferential (fourDifferential x) = fun _ => 0 := by
  funext s
  rcases s with ⟨a, b, c⟩
  cases a
  · exact congrFun (tailDifferential_squared (slice x false)) (b, c)
  · change tailDifferential (slice x false) (b, c) -
        tailDifferential (fun p => slice x false p - tailDifferential (slice x true) p) (b, c) = 0
    rw [tailDifferential_sub, tailDifferential_squared]
    simp [Rat.sub_eq_add_neg, Rat.add_zero, Rat.add_neg_cancel]

/-- Lower the first crossing coordinate by one, reversing the edge of sign +1. -/
def fourHomotopy (x : State → Rat) : State → Rat
  | (false, b, c) => x (true, b, c)
  | (true, _, _) => 0

theorem four_contraction (x : State → Rat) (s : State) :
    fourDifferential (fourHomotopy x) s + fourHomotopy (fourDifferential x) s = x s := by
  rcases s with ⟨a, b, c⟩
  cases a
  · change tailDifferential (slice x true) (b, c) +
        (x (false, b, c) - tailDifferential (slice x true) (b, c)) = x (false, b, c)
    rw [Rat.add_comm, Rat.sub_add_cancel]
  · change x (true, b, c) - tailDifferential (fun _ => 0) (b, c) + 0 = x (true, b, c)
    rw [tailDifferential_zero]
    simp [Rat.sub_eq_add_neg, Rat.add_zero]

/-- The only map in q-degree six has source in height two and target in height three. -/
def sixDifferential (x : Fin 3 → Rat) : Fin 2 → Rat
  | 0 => x 0 - x 1
  | _ => x 2 - x 1

theorem six_matrix_entry :
    ∀ i : Fin 3, ∀ j : Fin 2,
      (entry (sixSource i) (sixTarget j) : Rat) =
        sixDifferential (fun k => if k = i then 1 else 0) j := by decide +kernel

def sixSection (y : Fin 2 → Rat) : Fin 3 → Rat
  | 0 => y 0
  | 1 => 0
  | _ => y 1

theorem six_surjective : Function.Surjective sixDifferential := by
  intro y
  refine ⟨sixSection y, ?_⟩
  funext j
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> simp [sixDifferential, sixSection, Rat.sub_eq_add_neg, Rat.add_zero]

theorem six_kernel (x : Fin 3 → Rat) :
    sixDifferential x = (fun _ => 0) ↔ ∃ a : Rat, x = fun _ => a := by
  constructor
  · intro hx
    have h0 : x 0 - x 1 = 0 := congrFun hx 0
    have h2 : x 2 - x 1 = 0 := congrFun hx 1
    have equalOfSubZero {a b : Rat} (h : a - b = 0) : a = b := by
      calc
        a = a - b + b := Rat.sub_add_cancel.symm
        _ = b := by rw [h, Rat.zero_add]
    have h0 := equalOfSubZero h0
    have h2 := equalOfSubZero h2
    refine ⟨x 1, ?_⟩
    funext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl
    · exact h0
    · rfl
    · exact h2
  · rintro ⟨a, rfl⟩
    funext j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> simp [sixDifferential, Rat.sub_self]

/-- The degree-four column contains generators of both homological parities,
although its Euler coefficient is zero and its complex is contractible. -/
theorem degree_four_cancels :
    closureEulerCoefficient 4 = 0 ∧
      ∃ a ∈ quantumBasis 4, ∃ b ∈ quantumBasis 4,
        (degree a).1 % 2 = 0 ∧ (degree b).1 % 2 = 1 := by
  refine ⟨by decide, fourGenerator (false, false, false), by decide,
    fourGenerator (true, false, false), by decide, by decide, by decide⟩

end Jones.Khovanov.TangleTrefoil
