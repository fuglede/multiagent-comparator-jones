import Proofs.MatchingTable4
import Proofs.SparseLaurentEvaluation
import Proofs.BracketTanglePairing
import Proofs.LaurentConvolution
import Proofs.MatchingLaurentEvaluation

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
def claspBasisPolynomialFor (word : BraidWord 3) (leftCap rightCap : Bool) : Polynomial :=
  let fixed := basisClosure leftCap rightCap
  (smoothingStates word).foldl (fun acc (rs,e) =>
    addShift acc (loopPolynomial (stateCircles fixed rs - 1)) e 1) []

def claspBasisPolynomial : Bool → Bool → Polynomial := claspBasisPolynomialFor claspWord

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
theorem claspBasisPolynomialFor_correct (word : BraidWord 3) (leftCap rightCap : Bool) (e : Int) :
    coefficient (claspBasisPolynomialFor word leftCap rightCap) e =
      ((bracketStates word).map fun (rs,w) =>
        loopPowerCoefficient (componentCount (rs ++ smoothingRows (basisClosure leftCap rightCap))-1) (e-w)).sum := by
  rw [claspBasisPolynomialFor, coefficient_stateFold, bracketStates_eq, List.map_map]
  simp only [show coefficient [] e = 0 from rfl, Int.zero_add]
  congr 1
  apply List.map_congr_left
  rintro ⟨rs,w⟩ _
  simp only [Function.comp_def, stateCircles, ← Strands4.model.componentCount_eq,
    smoothingRows, List.map_append]

theorem claspBasisPolynomial_correct (leftCap rightCap : Bool) (e : Int) :
    coefficient (claspBasisPolynomial leftCap rightCap) e =
      ((bracketStates claspWord).map fun (rs,w) =>
        loopPowerCoefficient (componentCount (rs ++ smoothingRows (basisClosure leftCap rightCap))-1) (e-w)).sum :=
  claspBasisPolynomialFor_correct claspWord leftCap rightCap e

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

private theorem claspCount_positive (m : Fin 14) (rs : List (Smoothing 3)) : 0 < Strands4.model.count m rs := by
  induction rs generalizing m with
  | nil =>
    have closes : ∀ i : Fin 14, 0 < Strands4.model.closes i := by decide +kernel
    exact closes m
  | cons s rs ih =>
    exact Nat.lt_of_lt_of_le (ih (Strands4.model.appendSmoothing m s).2) (Nat.le_add_left _ _)

private def basisWeight (a : Rat) (fixed : List (Smoothing 3)) (m : Fin 14)
    (state : List (Smoothing 3) × Int) : Rat :=
  a ^ state.2 * TwoPassTrace.loopValue a ^ (Strands4.model.count m (state.1 ++ fixed) - 1)

private theorem basisWeight_step (a : Rat) (ha : a ≠ 0) (fixed : List (Smoothing 3))
    (m : Fin 14) (s : Smoothing 3) (rs : List (Smoothing 3)) (e d : Int) :
    basisWeight a fixed m (s :: rs,e+d) =
      let step := Strands4.model.appendSmoothing m s
      a ^ d * TwoPassTrace.loopValue a ^ step.1 * basisWeight a fixed step.2 (rs,e) := by
  let step := Strands4.model.appendSmoothing m s
  have pos := claspCount_positive step.2 (rs ++ fixed)
  have count : step.1 + Strands4.model.count step.2 (rs ++ fixed) - 1 =
      step.1 + (Strands4.model.count step.2 (rs ++ fixed) - 1) := by omega
  change a ^ (e+d) * TwoPassTrace.loopValue a ^ (step.1 + Strands4.model.count step.2 (rs ++ fixed) - 1) = _
  rw [count, Rat.zpow_add ha, Lean.Grind.Semiring.pow_add]
  unfold basisWeight
  grind

private def basisSum (a : Rat) (fixed : List (Smoothing 3)) (m : Fin 14) (w : BraidWord 3) : Rat :=
  ((smoothingStates w).map (basisWeight a fixed m)).sum

private theorem basisSum_cons (a : Rat) (ha : a ≠ 0) (fixed : List (Smoothing 3))
    (m : Fin 14) (c : Crossing 3) (w : BraidWord 3) :
    basisSum a fixed m (c :: w) =
      let step := Strands4.model.appendSmoothing m (c.index,true)
      a ^ c.sign.exponent * basisSum a fixed m w +
        a ^ (-c.sign.exponent) * TwoPassTrace.loopValue a ^ step.1 * basisSum a fixed step.2 w := by
  simp only [basisSum, smoothingStates, List.map_flatMap]
  induction smoothingStates w with
  | nil => simp [Rat.mul_zero, Rat.add_zero]
  | cons state states ih =>
    obtain ⟨rs,e⟩ := state
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.sum_cons, Int.sub_eq_add_neg, basisWeight_step a ha, Strands4.vertical,
      Rat.pow_zero, Rat.mul_one] at ih ⊢
    grind

private def basisTrace (a : Rat) (fixed : List (Smoothing 3)) (w : BraidWord 3) : Array Rat :=
  w.foldr (fun c tail => Array.ofFn fun m =>
    let (loops,target) := Strands4.model.appendSmoothing m (c.index,true)
    a ^ c.sign.exponent * tail[m.val]! +
      a ^ (-c.sign.exponent) * TwoPassTrace.loopValue a ^ loops * tail[target.val]!)
    (Array.ofFn fun m => TwoPassTrace.loopValue a ^ (Strands4.model.count m fixed - 1))

private theorem lookup_basis (f : Fin 14 → Rat) (m : Fin 14) : (Array.ofFn f)[m.val]! = f m := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem basisTrace_eq (a : Rat) (ha : a ≠ 0) (fixed : List (Smoothing 3))
    (w : BraidWord 3) (m : Fin 14) : (basisTrace a fixed w)[m.val]! = basisSum a fixed m w := by
  induction w generalizing m with
  | nil =>
    simp [basisTrace, basisSum, basisWeight, smoothingStates,
      Rat.zpow_zero, Rat.one_mul, Rat.add_zero]
  | cons c w ih =>
    simp only [basisTrace, List.foldr_cons, lookup_basis, basisSum_cons a ha]
    rw [← ih m, ← ih (Strands4.model.appendSmoothing m (c.index,true)).2]
    rfl

/-- Evaluate a fixed clasp basis closure from any boundary matching. -/
def claspBasisEvaluationFrom (a : Rat) (w : BraidWord 3) (leftCap rightCap : Bool)
    (m : Fin 14) : Rat :=
  (basisTrace a (basisClosure leftCap rightCap) w)[m.val]!

theorem claspBasisEvaluationFrom_nil (a : Rat) (leftCap rightCap : Bool) (m : Fin 14) :
    claspBasisEvaluationFrom a [] leftCap rightCap m =
      TwoPassTrace.loopValue a ^ (Strands4.model.count m (basisClosure leftCap rightCap) - 1) := by
  simp only [claspBasisEvaluationFrom, basisTrace, List.foldr_nil, lookup_basis]

theorem claspBasisEvaluationFrom_cons (a : Rat) (c : Crossing 3) (w : BraidWord 3)
    (leftCap rightCap : Bool) (m : Fin 14) :
    claspBasisEvaluationFrom a (c :: w) leftCap rightCap m =
      let step := Strands4.model.appendSmoothing m (c.index,true)
      a ^ c.sign.exponent * claspBasisEvaluationFrom a w leftCap rightCap m +
        a ^ (-c.sign.exponent) * TwoPassTrace.loopValue a ^ step.1 *
          claspBasisEvaluationFrom a w leftCap rightCap step.2 := by
  simp only [claspBasisEvaluationFrom, basisTrace, List.foldr_cons, lookup_basis]

/-- Evaluate a fixed clasp basis closure with one scalar per boundary matching. -/
def claspBasisEvaluation (a : Rat) (w : BraidWord 3) (leftCap rightCap : Bool) : Rat :=
  claspBasisEvaluationFrom a w leftCap rightCap Strands4.model.identity

private theorem evaluate_basisFold (a : Rat) (ha : a ≠ 0) (fixed : List (Smoothing 3))
    (states : List (List (Smoothing 3) × Int)) (acc : Polynomial) :
    evaluate a (states.foldl (fun p (rs,e) => addShift p (loopPolynomial (stateCircles fixed rs-1)) e 1) acc) =
      evaluate a acc + (states.map (basisWeight a fixed Strands4.model.identity)).sum := by
  induction states generalizing acc with
  | nil => simp [Rat.add_zero]
  | cons state states ih =>
    obtain ⟨rs,e⟩ := state
    rw [List.foldl_cons, ih, evaluate_addShift _ ha, loopPolynomial, evaluate_timesLoopPower a ha]
    simp only [show evaluate a [(0,1)] = 1 by simp [evaluate, Rat.zpow_zero, Rat.add_zero],
      List.map_cons, List.sum_cons, basisWeight, stateCircles, Rat.intCast_one, Rat.mul_one, Rat.one_mul]
    exact Rat.add_assoc ..

theorem claspBasisEvaluation_correct (a : Rat) (ha : a ≠ 0) (w : BraidWord 3) (leftCap rightCap : Bool) :
    claspBasisEvaluation a w leftCap rightCap = evaluate a (claspBasisPolynomialFor w leftCap rightCap) := by
  rw [claspBasisEvaluation, claspBasisEvaluationFrom, basisTrace_eq a ha, claspBasisPolynomialFor,
    evaluate_basisFold a ha]
  simp only [basisSum, show evaluate a [] = 0 from rfl, Rat.zero_add]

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

/-- Extend the four endpoint closures by linearity in each tangle. -/
def claspBracketFromBasis (basis : Bool → Bool → Polynomial) (x y : BracketVector) : Polynomial :=
  add (add (product (basis false false) (product x.through y.through))
           (product (basis false true) (product x.through y.capCup)))
      (add (product (basis true false) (product x.capCup y.through))
           (product (basis true true) (product x.capCup y.capCup)))

def claspBracketFor (word : BraidWord 3) (x y : BracketVector) : Polynomial :=
  claspBracketFromBasis (claspBasisPolynomialFor word) x y

def claspBracket : BracketVector → BracketVector → Polynomial := claspBracketFor claspWord

private theorem coefficient_productFold (p q acc : Polynomial) (e : Int) :
    coefficient (q.foldl (fun w (d,c) => addShift w p d c) acc) e =
      coefficient acc e + convolution q p e := by
  induction q generalizing acc with
  | nil => simp
  | cons term tail ih =>
    obtain ⟨d,c⟩ := term
    rw [List.foldl_cons, ih, coefficient_addShift, convolution_cons_left]
    omega

private theorem coefficient_product_eq (p q : Polynomial) :
    coefficient (product p q) = coefficient (multiplyTerms p q) := by
  funext e
  rw [product, coefficient_productFold, coefficient_multiplyTerms, convolution_comm q p]
  exact Int.zero_add _

private theorem coefficient_add (p q : Polynomial) (e : Int) :
    coefficient (add p q) e = coefficient p e + coefficient q e := by
  simp [add, coefficient_addShift]

/-- Read the four clasp pairings as convolution of their monomial lists. -/
theorem coefficient_claspBracketFromBasis (basis : Bool → Bool → Polynomial) (x y : BracketVector) (e : Int) :
    coefficient (claspBracketFromBasis basis x y) e =
      (convolution (multiplyTerms (basis false false) x.through) y.through e +
        convolution (multiplyTerms (basis false true) x.through) y.capCup e) +
      (convolution (multiplyTerms (basis true false) x.capCup) y.through e +
        convolution (multiplyTerms (basis true true) x.capCup) y.capCup e) := by
  have pair (p q r : Polynomial) : coefficient (product p (product q r)) e =
      convolution (multiplyTerms p q) r e := by
    rw [coefficient_product_eq, coefficient_multiplyTerms, convolution_congr rfl (coefficient_product_eq q r),
      ← convolution_multiplyTerms_left]
  simp only [claspBracketFromBasis, coefficient_add, pair]

theorem evaluate_claspBracketFromBasis (a : Rat) (ha : a ≠ 0) (basis : Bool → Bool → Polynomial)
    (x y : BracketVector) : evaluate a (claspBracketFromBasis basis x y) =
      evaluate a (basis false false) * evaluate a x.through * evaluate a y.through +
      evaluate a (basis false true) * evaluate a x.through * evaluate a y.capCup +
      evaluate a (basis true false) * evaluate a x.capCup * evaluate a y.through +
      evaluate a (basis true true) * evaluate a x.capCup * evaluate a y.capCup := by
  simp only [claspBracketFromBasis, evaluate_add _ ha, evaluate_product _ ha]
  grind

theorem evaluate_claspBracketFor (a : Rat) (ha : a ≠ 0) (word : BraidWord 3) (x y : BracketVector) :
    evaluate a (claspBracketFor word x y) =
      evaluate a (claspBasisPolynomialFor word false false) * evaluate a x.through * evaluate a y.through +
      evaluate a (claspBasisPolynomialFor word false true) * evaluate a x.through * evaluate a y.capCup +
      evaluate a (claspBasisPolynomialFor word true false) * evaluate a x.capCup * evaluate a y.through +
      evaluate a (claspBasisPolynomialFor word true true) * evaluate a x.capCup * evaluate a y.capCup :=
  evaluate_claspBracketFromBasis a ha (claspBasisPolynomialFor word) x y

/-- Evaluate the clasp after filling its two slots by Laurent tangle vectors. -/
def claspEvaluation (a : Rat) (word : BraidWord 3) (x y : BracketVector) : Rat :=
  let xt := evaluate a x.through
  let xc := evaluate a x.capCup
  let yt := evaluate a y.through
  let yc := evaluate a y.capCup
  claspBasisEvaluation a word false false * xt * yt + claspBasisEvaluation a word false true * xt * yc +
    claspBasisEvaluation a word true false * xc * yt + claspBasisEvaluation a word true true * xc * yc

theorem claspEvaluation_correct (a : Rat) (ha : a ≠ 0) (word : BraidWord 3) (x y : BracketVector) :
    claspEvaluation a word x y = evaluate a (claspBracketFor word x y) := by
  simp only [claspEvaluation, claspBasisEvaluation_correct a ha, evaluate_claspBracketFor a ha]

/-- Evaluating the exact Laurent clasp gives its bilinear boundary pairing. -/
theorem evaluate_claspBracket (a : Rat) (ha : a ≠ 0) (x y : BracketVector) :
    evaluate a (claspBracket x y) =
      evaluate a (claspBasisPolynomial false false) * evaluate a x.through * evaluate a y.through +
      evaluate a (loopPolynomial 2) *
        (evaluate a x.through*evaluate a y.capCup + evaluate a x.capCup*evaluate a y.through) +
      evaluate a (loopPolynomial 1) * evaluate a x.capCup * evaluate a y.capCup := by
  rw [claspBracket, evaluate_claspBracketFor a ha]
  change _ * _ * _ + evaluate a (claspBasisPolynomial false true) * _ * _ +
    evaluate a (claspBasisPolynomial true false) * _ * _ +
    evaluate a (claspBasisPolynomial true true) * _ * _ = _
  rw [claspBasis_through_cap, claspBasis_cap_through, claspBasis_cap_cap]
  simp only [claspBasisPolynomial, Rat.mul_add, Rat.mul_assoc, Rat.add_assoc]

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
