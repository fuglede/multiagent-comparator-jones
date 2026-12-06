import Proofs.LaurentAtOne
import Proofs.KhovanovEuler
import Std.Data.HashMap

/-!
# Exact Laurent-polynomial evaluation for closed braids

The reference evaluator assembles the state sum as a sparse polynomial.
The independent evaluator transfers boundary matchings across each row and
incorporates a loop factor whenever an interior component closes.
-/

namespace Jones.ExactEvaluator

open SparseLaurent

private def writhe (b : Braid) : Int :=
  (b.word.map fun c => c.sign.exponent).sum

private def paritySign (w : Int) : Int :=
  if w % 2 = 0 then 1 else -1

private def normalize (p : Polynomial) (w : Int) : Polynomial :=
  addShift [] p (-3*w) (paritySign w)

private def addResolved (p : Polynomial) (state : List (Fin n × Routing) × Int) : Polynomial :=
  addShift p (loopPolynomial (componentCount state.1 - 1)) state.2 1

/-- Assemble the reference bracket state sum once, in sparse form. -/
def referencePolynomial (b : Braid) : Polynomial :=
  normalize ((bracketStates b.word).foldl addResolved []) (writhe b)

private theorem coefficient_foldResolved (states : List (List (Fin n × Routing) × Int))
    (p : Polynomial) (e : Int) :
    coefficient (states.foldl addResolved p) e =
      coefficient p e + ((states.map fun (rows, a) =>
        loopPowerCoefficient (componentCount rows - 1) (e - a)).sum) := by
  induction states generalizing p with
  | nil => simp
  | cons state states ih =>
    obtain ⟨rows, a⟩ := state
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, addResolved,
      coefficient_addShift, coefficient_loopPolynomial, Int.one_mul, Int.add_assoc]

/-- Every coefficient of the complete reference polynomial is certified
against the statement, including exponents outside its finite support. -/
theorem referencePolynomial_correct (b : Braid) (e : Int) :
    coefficient (referencePolynomial b) e = jonesCoefficient b e := by
  simp only [referencePolynomial, normalize, coefficient_addShift, coefficient_foldResolved,
    show ∀ k, coefficient [] k = 0 from fun _ => rfl, Int.zero_add]
  have h : e - -3 * writhe b = e + 3 * writhe b := by omega
  rw [h]
  rfl

private theorem valueAtOne_foldResolved (states : List (List (Fin n × Routing) × Int))
    (p : Polynomial) :
    valueAtOne (states.foldl addResolved p) =
      valueAtOne p + (states.map fun (rows, _) => (-2 : Int) ^ (componentCount rows - 1)).sum := by
  induction states generalizing p with
  | nil => simp
  | cons state states ih =>
    obtain ⟨rows, exp⟩ := state
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, addResolved, valueAtOne_addShift,
      valueAtOne_loopPolynomial, Int.one_mul, Int.add_assoc]

/-- Evaluation of the exact state sum at one, before reducing its
sum of loop weights using the routing relation. -/
theorem referencePolynomial_valueAtOne (b : Braid) :
    valueAtOne (referencePolynomial b) =
      Khovanov.paritySign (Khovanov.writhe b.word) *
        ((bracketStates b.word).map fun (rows, _) => (-2 : Int) ^ (componentCount rows - 1)).sum := by
  simp only [referencePolynomial, normalize, valueAtOne_addShift, valueAtOne_foldResolved, valueAtOne_nil, Int.zero_add]
  rfl

/-- On `n` strands, endpoints `0,…,n-1` are on the top boundary and
`n,…,2n-1` on the current boundary. Each entry is its endpoint's partner. -/
abbrev Matching := Array Nat

/-- Pair the top and current endpoints in each column. -/
def identityMatching (n : Nat) : Matching :=
  (List.range n).toArray.map (· + n) ++ (List.range n).toArray

/-- Cap the two current endpoints and replace them by the new cup. A cap
on existing partners closes a loop. Otherwise their partners are joined. -/
def addCup (matching : Matching) (n i : Nat) : Matching × Bool :=
  let a := n+i
  let b := a+1
  let p := matching[a]!
  let q := matching[b]!
  if p = b then (matching, true)
  else
    let matching := (matching.set! p q).set! q p
    ((matching.set! a b).set! b a, false)

/-- Each pair initially carries the index of its smaller endpoint. -/
def matchingLabels (matching : Matching) : Array Nat :=
  matching.mapIdx (fun i partner => min i partner)

/-- Merge the labels at the ends of one closure edge. -/
def mergeClosureColumn (n : Nat) (labels : Array Nat) (i : Nat) : Array Nat :=
  let top := labels[i]!
  let bottom := labels[n+i]!
  if top = bottom then labels
  else labels.map (fun label => if label = bottom then top else label)

/-- The labels initially identify the matching edges. Each closure edge
merges two labels, leaving one distinct label per closed component. -/
def closureCircles (matching : Matching) (n : Nat) : Nat :=
  let labels := (List.range n).foldl (mergeClosureColumn n) (matchingLabels matching)
  labels.toList.eraseDups.length

/-- Laurent weights indexed by their current boundary matching. -/
abbrev Transfer := Std.HashMap Matching Polynomial

/-- Add a shifted Laurent weight to the indicated matching. -/
def addState (states : Transfer) (matching : Matching) (p : Polynomial) (shift : Int) :
    Transfer :=
  let p := addShift (states.getD matching []) p shift 1
  if p.isEmpty then states.erase matching else states.insert matching p

/-- Accumulate the two smoothing contributions of a single matching. -/
def transferEntry (c : Crossing gaps) (next : Transfer) (entry : Matching × Polynomial) : Transfer :=
  let (matching,p) := entry
  let s := c.sign.exponent
  let next := addState next matching p s
  let (cupped, loopClosed) := addCup matching (gaps+1) c.index.val
  let cupWeight := if loopClosed then timesLoop p else p
  addState next cupped cupWeight (-s)

/-- Accumulate the two smoothing contributions of every current matching. -/
def transferCrossing (states : Transfer) (c : Crossing gaps) : Transfer :=
  states.toList.foldl (transferEntry c) ∅

/-- Evaluate via the two local smoothing operators on boundary matchings.
Terms sharing a matching are combined before advancing the next row. -/
def fastPolynomial (b : Braid) : Polynomial :=
  let n := b.gaps + 1
  let start : Transfer := (∅ : Transfer).insert (identityMatching n) [(0, 1)]
  let states := b.word.foldl transferCrossing start
  let bracket := states.toList.foldl (fun acc (matching, p) =>
    addShift acc (timesLoopPower p (closureCircles matching n - 1)) 0 1) []
  normalize bracket (writhe b)

/-- A successful exact comparison certifies the fast polynomial for this word. -/
theorem fastPolynomial_correct_of_eq (b : Braid) (h : fastPolynomial b = referencePolynomial b)
    (e : Int) : coefficient (fastPolynomial b) e = jonesCoefficient b e := by
  rw [h, referencePolynomial_correct]

end Jones.ExactEvaluator
