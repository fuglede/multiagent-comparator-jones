import Proofs.MatchingTable4
import Proofs.SparseLaurentEvaluation
import Proofs.BracketTanglePairing

/-!
# Boundary closures of the Eliahou–Kauffman–Thistlethwaite clasp

Cable both strands of the two-crossing Hopf braid with two parallel strands.
Each cabled crossing has four rows, crossing the middle pair, then the two
outer pairs, then the middle pair again. The two adjacent pairs of closing
strands are the slots for the two tangles. Putting a cap and cup in a slot
joins its two top endpoints and its two bottom endpoints.
-/

namespace Jones.EKT

open BoundaryMatchingTransfer SparseLaurent

/-- The two cabled crossings of the Hopf clasp, read from top to bottom. -/
def claspWord : BraidWord 3 :=
  ([1,0,2,1,1,0,2,1] : List (Fin 3)).map fun i => ⟨i,.positive⟩

/-- A false flag leaves the two closing strands through. A true flag
joins the two endpoints on each side of the slot to one another. -/
def basisClosure (leftCap rightCap : Bool) : List (Smoothing 3) :=
  (if leftCap then [(0,true)] else []) ++ (if rightCap then [(2,true)] else [])

private def smoothingStates : BraidWord n → List (List (Smoothing n) × Int)
  | [] => [([],0)]
  | c :: w => (smoothingStates w).flatMap fun (rs,e) =>
      [((c.index,false) :: rs,e+c.sign.exponent),((c.index,true) :: rs,e-c.sign.exponent)]

private theorem bracketStates_eq (w : BraidWord n) :
    bracketStates w = (smoothingStates w).map fun (rs,e) => (smoothingRows rs,e) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [bracketStates, ih, smoothingStates, List.flatMap_map, List.map_flatMap]
    rfl

private def stateCircles (fixed : List (Smoothing 3)) (rs : List (Smoothing 3)) : Nat :=
  Strands4.model.count Strands4.model.identity (rs ++ fixed)

/-- State expansion with the fixed endpoint connections, using only the
verified fourteen-state matching transfer for circle counts. -/
def claspBasisPolynomial (leftCap rightCap : Bool) : Polynomial :=
  let fixed := basisClosure leftCap rightCap
  (smoothingStates claspWord).foldl (fun acc (rs,e) =>
    addShift acc (loopPolynomial (stateCircles fixed rs - 1)) e 1) []

private theorem coefficient_stateFold (fixed : List (Smoothing 3))
    (states : List (List (Smoothing 3) × Int)) (acc : Polynomial) (e : Int) :
    coefficient (states.foldl (fun p (rs,w) => addShift p (loopPolynomial (stateCircles fixed rs-1)) w 1) acc) e =
      coefficient acc e + (states.map fun (rs,w) => loopPowerCoefficient (stateCircles fixed rs-1) (e-w)).sum := by
  induction states generalizing acc with
  | nil => simp
  | cons state states ih =>
    obtain ⟨rs,w⟩ := state
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, coefficient_addShift,
      coefficient_loopPolynomial, Int.one_mul]
    omega

/-- The clasp coefficient agrees with the graph state sum. The two
noncrossing endpoint pairings are appended as fixed smoothing rows. -/
theorem claspBasisPolynomial_correct (leftCap rightCap : Bool) (e : Int) :
    coefficient (claspBasisPolynomial leftCap rightCap) e =
      ((bracketStates claspWord).map fun (rs,w) =>
        loopPowerCoefficient (componentCount (rs ++ smoothingRows (basisClosure leftCap rightCap))-1) (e-w)).sum := by
  rw [claspBasisPolynomial, coefficient_stateFold, bracketStates_eq, List.map_map]
  simp only [show coefficient [] e = 0 from rfl, Int.zero_add]
  congr 1
  apply List.map_congr_left
  rintro ⟨rs,w⟩ _
  simp only [Function.comp_def, stateCircles, ← Strands4.model.componentCount_eq,
    smoothingRows, List.map_append]

/-- Both tangles through give the two-parallel Hopf clasp. -/
theorem claspBasis_through_through : claspBasisPolynomial false false =
    [(-14,-1),(-6,-1),(-2,-2),(2,-2),(6,-1),(14,-1)] := by
  decide +kernel

/-- Capping either one of the slots gives the three-component unlink bracket. -/
theorem claspBasis_through_cap : claspBasisPolynomial false true = loopPolynomial 2 := by
  decide +kernel

theorem claspBasis_cap_through : claspBasisPolynomial true false = loopPolynomial 2 := by
  decide +kernel

/-- Capping both slots gives the two-component unlink bracket. -/
theorem claspBasis_cap_cap : claspBasisPolynomial true true = loopPolynomial 1 := by
  decide +kernel

section Laurent

open Lean.Grind

private def add (p q : Polynomial) : Polynomial := addShift p q 0 1

private def product (p q : Polynomial) : Polynomial :=
  q.foldl (fun acc (d,c) => addShift acc p d c) []

private theorem evaluate_product_aux (a : Rat) (ha : a ≠ 0) (p q acc : Polynomial) :
    evaluate a (q.foldl (fun poly (d,c) => addShift poly p d c) acc) =
      evaluate a acc + evaluate a p * evaluate a q := by
  induction q generalizing acc with
  | nil => simp [evaluate, Rat.mul_zero, Rat.add_zero]
  | cons term tail ih =>
    obtain ⟨d,c⟩ := term
    rw [List.foldl_cons, ih, evaluate_addShift _ ha]
    change _ = evaluate a acc + evaluate a p*((c : Rat)*a^d+evaluate a tail)
    grind

private theorem evaluate_product (a : Rat) (ha : a ≠ 0) (p q : Polynomial) :
    evaluate a (product p q) = evaluate a p*evaluate a q := by
  rw [product, evaluate_product_aux a ha]
  exact Rat.zero_add _

private theorem evaluate_add (a : Rat) (ha : a ≠ 0) (p q : Polynomial) :
    evaluate a (add p q) = evaluate a p+evaluate a q := by
  rw [add, evaluate_addShift _ ha]
  simp

/-- The basis for the tangle vector is the horizontal through pairing
followed by the vertical cap-and-cup pairing. -/
abbrev BracketVector := TL₂.Vector Polynomial

/-- Extend the four checked endpoint closures by linearity in each tangle. -/
def claspBracket (x y : BracketVector) : Polynomial :=
  add (add (product (claspBasisPolynomial false false) (product x.through y.through))
           (product (claspBasisPolynomial false true) (product x.through y.capCup)))
      (add (product (claspBasisPolynomial true false) (product x.capCup y.through))
           (product (claspBasisPolynomial true true) (product x.capCup y.capCup)))

/-- Evaluating the exact Laurent clasp gives its bilinear boundary pairing. -/
theorem evaluate_claspBracket (a : Rat) (ha : a ≠ 0) (x y : BracketVector) :
    evaluate a (claspBracket x y) =
      evaluate a (claspBasisPolynomial false false) * evaluate a x.through * evaluate a y.through +
      evaluate a (loopPolynomial 2) *
        (evaluate a x.through*evaluate a y.capCup + evaluate a x.capCup*evaluate a y.through) +
      evaluate a (loopPolynomial 1) * evaluate a x.capCup * evaluate a y.capCup := by
  simp only [claspBracket, evaluate_add _ ha, evaluate_product _ ha,
    claspBasis_through_cap, claspBasis_cap_through, claspBasis_cap_cap]
  grind

/-- The horizontal sum of two tangles. Two cap-and-cup states create
one interior circle. -/
def horizontalBracket (x y : BracketVector) : BracketVector :=
  ⟨product x.through y.through,
    add (add (product x.through y.capCup) (product x.capCup y.through))
      (timesLoop (product x.capCup y.capCup))⟩

/-- The vertical sum exchanges the roles of the two boundary pairings. -/
def verticalBracket (x y : BracketVector) : BracketVector :=
  ⟨add (add (product x.capCup y.through) (product x.through y.capCup))
      (timesLoop (product x.through y.through)), product x.capCup y.capCup⟩

/-- The integer tangle 1 has one crossing with bracket vector `(A, A⁻¹)`. -/
def positiveCrossing : BracketVector := ⟨[(1,1)],[(-1,1)]⟩

def integerTwist : Nat → BracketVector
  | 0 => ⟨[(0,1)],[]⟩
  | n+1 => horizontalBracket (integerTwist n) positiveCrossing

/-- The tangle `5·1·2`, presented as the vertical sum of `5` and `1`
followed by the horizontal sum with `2`. -/
def tangleFiveOneTwo : BracketVector :=
  horizontalBracket (verticalBracket (integerTwist 5) positiveCrossing) (integerTwist 2)

private def invertPowers (p : Polynomial) : Polynomial :=
  p.foldl (fun acc (e,c) => addTerm (-e) c acc) []

/-- Mirroring a tangle fixes its endpoint pairings and exchanges `A` and `A⁻¹`. -/
def mirrorBracket (x : BracketVector) : BracketVector :=
  ⟨invertPowers x.through,invertPowers x.capCup⟩

/-- The exact bracket of the clasp of `5·1·2` and its mirror. -/
theorem fiveOneTwo_clasp_bracket :
    claspBracket tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) = loopPolynomial 1 := by
  decide +kernel

end Laurent
end Jones.EKT
