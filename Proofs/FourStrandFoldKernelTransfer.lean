import Proofs.IntegerLaurentReciprocal
import Proofs.LaurentCornerMatrix
import Proofs.FourStrandCyclicFoldKernel

/-!
# Laurent transfers between the two folding-kernel eigenbases

The parameter `u` is the negative of the standard Burau parameter.
Both changes of basis are cleared by `1-u`. The ordinary transitions
have degree range at most two above any of their four outer corners.
Each nonzero outer corner of the reference transition has degree two
or four.
-/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind SparseLaurent LaurentCornerMatrix

private abbrev RawMatrix := Matrix Polynomial

private def rawMul (p q : Polynomial) : Polynomial :=
  q.foldl (fun acc (d,c) => addShift acc p d c) []

private theorem evaluate_rawMul (t : Parameter) (p q : Polynomial) :
    evaluate t.val (rawMul p q) = evaluate t.val p*evaluate t.val q := by
  have loop (acc : Polynomial) (v : Polynomial) :
      evaluate t.val (v.foldl (fun a (d,c) => addShift a p d c) acc) =
        evaluate t.val acc+evaluate t.val p*evaluate t.val v := by
    induction v generalizing acc with
    | nil => simp [evaluate,Rat.mul_zero,Rat.add_zero]
    | cons term v ih =>
      obtain ⟨d,c⟩ := term
      rw [List.foldl_cons,ih,evaluate_addShift _ t.property]
      change _ = _ + _ * ((c:Rat)*t.val^d+evaluate t.val v)
      grind only
  rw [rawMul,loop]
  change 0+_ = _
  exact Rat.zero_add _

private def rawAdd (p q : Polynomial) : Polynomial := addShift p q 0 1

private theorem lift_add (p q : Polynomial) : ofPolynomial (rawAdd p q) = ofPolynomial p+ofPolynomial q := by
  apply ext_value
  intro t
  change evaluate t.val (addShift p q 0 1) = evaluate t.val p+evaluate t.val q
  rw [evaluate_addShift _ t.property]
  simp [Rat.one_mul]

private theorem lift_mul (p q : Polynomial) : ofPolynomial (rawMul p q) = ofPolynomial p*ofPolynomial q :=
  ext_value fun t => evaluate_rawMul t p q

private def rawId : RawMatrix := fun i j => if i = j then [(0,1)] else []

private def rawMatMul (a b : RawMatrix) : RawMatrix := fun i j =>
  rawAdd (rawAdd (rawMul (a i 0) (b 0 j)) (rawMul (a i 1) (b 1 j))) (rawMul (a i 2) (b 2 j))

private def liftMatrix (a : RawMatrix) : Matrix Laurent := fun i j => ofPolynomial (a i j)

private theorem liftMatrix_mul (a b : RawMatrix) :
    liftMatrix (rawMatMul a b) = mul (liftMatrix a) (liftMatrix b) := by
  funext i j
  simp [liftMatrix,rawMatMul,LaurentCornerMatrix.mul,lift_add,lift_mul]

private theorem liftMatrix_id : liftMatrix rawId = identity := by
  funext i j
  by_cases eq : i = j
  · simp [liftMatrix,rawId,identity,eq,show ofPolynomial [(0,1)] = 1 from monomial_zero]
  · simp [liftMatrix,rawId,identity,eq,show ofPolynomial [] = 0 from rfl]

private def rawGen (c : Crossing 3) : RawMatrix := fun i j =>
  if i ≠ c.index then rawId i j
  else if c.sign = .positive then
    if i = j then [(1,1)] else if j.val+1 = i.val then [(1,-1)] else if i.val+1 = j.val then [(0,1)] else []
  else if i = j then [(-1,1)] else if j.val+1 = i.val then [(0,1)] else if i.val+1 = j.val then [(-1,-1)] else []

private def rawWord (w : BraidWord 3) : RawMatrix := w.foldr (fun c m => rawMatMul (rawGen c) m) rawId

/-- The Burau matrix over the integer Laurent ring at formal parameter `-u`. -/
def wordMatrix (w : BraidWord 3) : Matrix Laurent := liftMatrix (rawWord w)

@[simp] theorem wordMatrix_nil : wordMatrix [] = identity := liftMatrix_id

private theorem wordMatrix_cons (c : Crossing 3) (w : BraidWord 3) :
    wordMatrix (c::w) = mul (liftMatrix (rawGen c)) (wordMatrix w) := liftMatrix_mul _ _

theorem wordMatrix_append (p q : BraidWord 3) : wordMatrix (p++q) = mul (wordMatrix p) (wordMatrix q) := by
  induction p with
  | nil => simp [identity_mul]
  | cons c p ih => rw [List.cons_append,wordMatrix_cons,ih,wordMatrix_cons,mul_assoc]

private theorem action_gen (t : Parameter) (c : Crossing 3) (v : Column3 Rat) :
    applyColumn (eval t (liftMatrix (rawGen c))) v = burauGenerator (-t.val) (-t.val⁻¹) c v := by
  funext i
  obtain ⟨j,s⟩ := c
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> cases s <;>
    simp [applyColumn,eval,liftMatrix,rawGen,rawId,ofPolynomial,evaluate,burauGenerator,
      Rat.zpow_zero,Rat.zpow_one,Field.zpow_neg_one] <;> grind

private theorem applyColumn_wordMatrix (t : Parameter) (w : BraidWord 3) (v : Column3 Rat) :
    applyColumn (eval t (wordMatrix w)) v = burauWord (-t.val) (-t.val⁻¹) w v := by
  induction w with
  | nil =>
    rw [wordMatrix_nil]
    have idEval : eval t identity = identity := by
      funext i j
      by_cases eq : i = j <;> simp [eval,identity,eq] <;> rfl
    rw [idEval]
    exact applyColumn_identity v
  | cons c w ih => rw [wordMatrix_cons,eval_mul,applyColumn_mul,ih,action_gen,burauWord]

/-- Evaluating the trace recovers the standard rational Burau trace. -/
theorem wordMatrix_trace (t : Parameter) (w : BraidWord 3) :
    (trace (wordMatrix w)).val t = standardBurauTrace (-t.val) (-t.val⁻¹) w := by
  rw [eval_trace]
  simp only [trace,standardBurauTrace, ← applyColumn_wordMatrix,applyColumn_basis]

private def rawBasis (dir : Int) : RawMatrix := fun i j =>
  if i = j then [(0,1),(1,-1)]
  else if j = 1 then (if i = 0 then [(0,dir)] else [(1,-dir)]) else []

/-- The eigenbasis of the first generator, cleared by `1-u`. -/
def basis : Matrix Laurent := liftMatrix (rawBasis 1)

/-- The inverse eigenbasis, cleared by `1-u`. -/
def dualBasis : Matrix Laurent := liftMatrix (rawBasis (-1))

/-- The common denominator used for the cleared basis and its inverse. -/
def denominator : Laurent := ofPolynomial [(0,1),(1,-1)]

private def rawBridge (s : Sign) : RawMatrix :=
  rawMatMul (rawMatMul (rawBasis (-1)) (rawGen ⟨1,s⟩)) (rawBasis 1)

/-- Transition from the first basis to the second, or back, with both denominators cleared. -/
def bridge (s : Sign) : Matrix Laurent := liftMatrix (rawBridge s)

theorem bridge_eq (s : Sign) : bridge s = mul (mul dualBasis (wordMatrix [⟨1,s⟩])) basis := by
  simp [bridge,rawBridge,liftMatrix_mul,dualBasis,basis,wordMatrix_cons,mul_identity]

/-- The outer basis indices are the possible preferred directions for
nonzero powers of either generator. -/
def OutsideIndex (i : Fin 3) : Prop := i = 0 ∨ i = 2

private def bridgeBound : Sign → Int
  | .positive => 3
  | .negative => 2

private def bridgeDegree (s : Sign) (i j : Fin 3) : Int :=
  if s = .positive then if i = 2 ∧ j = 0 then 3 else 1
  else if i = 0 ∧ j = 2 then 0 else 2

private theorem bridge_degree_bound (s : Sign) (i j : Fin 3) : DegreeLE (bridge s i j) (bridgeBound s) := by
  apply degreeLE_ofPolynomial
  cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    decide +kernel

private theorem bridge_degree_corner (s : Sign) {i j : Fin 3} (hi : OutsideIndex i) (hj : OutsideIndex j) :
    DegreeLE (bridge s i j) (bridgeDegree s i j) ∧
      laurentCoefficient (bridge s i j) (bridgeDegree s i j) ≠ 0 := by
  constructor
  · apply degreeLE_ofPolynomial
    cases s <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide +kernel
  · change laurentCoefficient (ofPolynomial (rawBridge s i j)) _ ≠ 0
    rw [laurentCoefficient_ofPolynomial]
    cases s <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide +kernel

/-- An ordinary transfer's outer corner is within two of the upper degree bound. -/
theorem bridge_bounds (s : Sign) {i j : Fin 3} (hi : OutsideIndex i) (hj : OutsideIndex j) :
    ∃ upper d : Int, 0 ≤ d ∧ upper ≤ d+2 ∧
      (∀ a b, DegreeLE (bridge s a b) upper) ∧ DegreeLE (bridge s i j) d ∧
      laurentCoefficient (bridge s i j) d ≠ 0 := by
  refine ⟨bridgeBound s,bridgeDegree s i j,?_,?_,bridge_degree_bound s,(bridge_degree_corner s hi hj).1,
    (bridge_degree_corner s hi hj).2⟩
  all_goals cases s <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide

private def rawRunBasis (second : Bool) : RawMatrix :=
  if second then rawMatMul (rawWord [⟨1,.positive⟩]) (rawBasis 1) else rawBasis 1

private def rawRunDualBasis (second : Bool) : RawMatrix :=
  if second then rawMatMul (rawBasis (-1)) (rawWord [⟨1,.negative⟩]) else rawBasis (-1)

def runBasis (second : Bool) : Matrix Laurent := liftMatrix (rawRunBasis second)

def runDualBasis (second : Bool) : Matrix Laurent := liftMatrix (rawRunDualBasis second)

/-- The factor left by multiplying a cleared change of basis and its cleared inverse. -/
def basisFactor : Laurent := denominator*denominator

private theorem basisFactor_sparse : basisFactor = ofPolynomial [(0,1),(1,-2),(2,1)] := by
  have h : rawMul [(0,1),(1,-1)] [(0,1),(1,-1)] = [(0,1),(1,-2),(2,1)] := by decide +kernel
  rw [basisFactor,denominator,← lift_mul,h]

theorem basisFactor_bound : DegreeLE basisFactor 2 := by
  rw [basisFactor_sparse]
  exact degreeLE_ofPolynomial (by decide)

/-- Cleared basis changes cancel up to their common scalar. -/
theorem runBasis_cancel (second : Bool) : mul (runBasis second) (runDualBasis second) = scale basisFactor identity := by
  rw [runBasis,runDualBasis,← liftMatrix_mul,basisFactor_sparse]
  let scaledIdentity : RawMatrix := fun i j => if i = j then [(0,1),(1,-2),(2,1)] else []
  have lifted : liftMatrix scaledIdentity = scale (ofPolynomial [(0,1),(1,-2),(2,1)]) identity := by
    funext i j
    by_cases same : i = j <;> simp [liftMatrix,scaledIdentity,scale,identity,same,Semiring.mul_one,
      Semiring.mul_zero,show ofPolynomial [] = 0 from rfl]
  rw [← lifted]
  congr 1
  funext i j
  cases second <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    decide +kernel

/-- For alternating consecutive generators, the positive bridge goes
from the first basis to the second and the negative bridge goes back. -/
theorem runBridge (second next : Bool) (different : second ≠ next) :
    mul (runDualBasis second) (runBasis next) = bridge (if second then .negative else .positive) := by
  cases second <;> cases next <;>
    simp_all [runDualBasis,runBasis,rawRunDualBasis,rawRunBasis,liftMatrix_mul,bridge_eq,basis,dualBasis,
      wordMatrix,mul_assoc]

private def rawReferenceBridge (last first : Bool) : RawMatrix :=
  rawMatMul (rawRunDualBasis last)
    (rawMatMul (rawWord (fifthPowerReferenceSeed .positive)) (rawRunBasis first))

/-- The transition through the reference word between the indicated bases. -/
def referenceBridge (last first : Bool) : Matrix Laurent := liftMatrix (rawReferenceBridge last first)

theorem runReferenceBridge (last first : Bool) :
    mul (runDualBasis last) (mul (wordMatrix (fifthPowerReferenceSeed .positive)) (runBasis first)) =
      referenceBridge last first := by
  simp [referenceBridge,rawReferenceBridge,liftMatrix_mul,runDualBasis,runBasis,wordMatrix]

private def referenceDegree (last first : Bool) (i j : Fin 3) : Int :=
  if last = first ∧ i = j ∧ i = (if last then 0 else 2) then 2 else 4

private theorem reference_degree_bound (last first : Bool) (i j : Fin 3) :
    DegreeLE (referenceBridge last first i j) 4 := by
  apply degreeLE_ofPolynomial
  cases last <;> cases first <;> rcases fin_three i with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem reference_degree_corner (last first : Bool) {i j : Fin 3}
    (hi : OutsideIndex i) (hj : OutsideIndex j) (allowed : last = false ∧ first = true → i ≠ j) :
    DegreeLE (referenceBridge last first i j) (referenceDegree last first i j) ∧
      laurentCoefficient (referenceBridge last first i j) (referenceDegree last first i j) ≠ 0 := by
  constructor
  · apply degreeLE_ofPolynomial
    cases last <;> cases first <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide +kernel
  · change laurentCoefficient (ofPolynomial (rawReferenceBridge last first i j)) _ ≠ 0
    rw [laurentCoefficient_ofPolynomial]
    cases last <;> cases first <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | exact False.elim (allowed ⟨rfl,rfl⟩ rfl) | decide +kernel

/-- The only outer corners that vanish are the equal-index entries when the
reference closes the first basis to the second. Every other outer corner
has degree two or four. -/
theorem reference_bounds (last first : Bool) {i j : Fin 3} (hi : OutsideIndex i) (hj : OutsideIndex j)
    (allowed : last = false ∧ first = true → i ≠ j) :
    ∃ d : Int, 2 ≤ d ∧ 4 ≤ d+2 ∧
      (∀ a b, DegreeLE (referenceBridge last first a b) 4) ∧
      DegreeLE (referenceBridge last first i j) d ∧
      laurentCoefficient (referenceBridge last first i j) d ≠ 0 := by
  have corner := reference_degree_corner last first hi hj allowed
  refine ⟨referenceDegree last first i j,?_,?_,reference_degree_bound last first,corner.1,corner.2⟩
  all_goals cases last <;> cases first <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide

/-- The coefficient of the exponent in each direction of the diagonal representation. -/
def direction (s : Sign) (i : Fin 3) : Int :=
  s.exponent * (if i = 0 then -1 else if i = 2 then 1 else 0)

def diagonalPower (s : Sign) (n : Nat) : Matrix Laurent :=
  diagonal (fun i => monomial (direction s i*n))

/-- A signed power adds its exponents on the diagonal. -/
theorem diagonalPower_add (s : Sign) (n m : Nat) :
    mul (diagonalPower s n) (diagonalPower s m) = diagonalPower s (n+m) := by
  funext i j
  rw [diagonalPower,diagonal_mul]
  by_cases same : i = j
  · subst j
    simp only [diagonalPower,diagonal,ite_true]
    rw [← monomial_add,Int.natCast_add,Int.mul_add]
  · simp [diagonalPower,diagonal,same,Semiring.mul_zero]

def kernelWord (second : Bool) (s : Sign) : BraidWord 3 :=
  if second then foldKernelSecondWord s else foldKernelFirstWord s

private def rawDiagonal (s : Sign) : RawMatrix := fun i j =>
  if i = j then [(direction s i,1)] else []

private theorem lift_rawDiagonal (s : Sign) : liftMatrix (rawDiagonal s) = diagonalPower s 1 := by
  funext i j
  by_cases same : i = j <;> simp [liftMatrix,rawDiagonal,diagonalPower,diagonal,same,monomial,
    show ofPolynomial [] = 0 from rfl]

private theorem onePower_basis (second : Bool) (s : Sign) :
    mul (wordMatrix (kernelWord second s)) (runBasis second) = mul (runBasis second) (diagonalPower s 1) := by
  rw [wordMatrix,runBasis,← lift_rawDiagonal,← liftMatrix_mul,← liftMatrix_mul]
  congr 1
  funext i j
  cases second <;> cases s <;> rcases fin_three i with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

/-- A kernel power acts diagonally in the corresponding cleared basis. -/
theorem power_basis (second : Bool) (s : Sign) (n : Nat) :
    mul (wordMatrix (List.replicate n (kernelWord second s)).flatten) (runBasis second) =
      mul (runBasis second) (diagonalPower s n) := by
  induction n with
  | zero =>
    have zeroDiag : diagonalPower s 0 = identity := by
      funext i j
      by_cases same : i = j <;> simp [diagonalPower,diagonal,identity,same,monomial_zero]
    simp [zeroDiag,identity_mul,mul_identity]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,wordMatrix_append,mul_assoc,ih,← mul_assoc,onePower_basis,
      mul_assoc,diagonalPower_add,Nat.add_comm 1 n]

/-- The eigenbasis index where a nonzero signed run has largest degree. -/
def preferredIndex (s : Sign) : Fin 3 := if s = .positive then 2 else 0

theorem preferredIndex_outside (s : Sign) : OutsideIndex (preferredIndex s) := by cases s <;> simp [OutsideIndex,preferredIndex]

/-- The number of copies assigned to the incoming edge of a signed run. -/
def incomingCopies (second : Bool) (s : Sign) : Nat :=
  (if second then 1 else 0)+(if s = .positive then 1 else 0)

/-- The entrywise degree bound that makes all nonpreferred rows lose at
least one degree after splitting runs of at least three copies. -/
def transferAllowance (second next : Bool) (s h : Sign) (d : Int) (i j : Fin 3) : Int :=
  d+(1-direction s i)*(3-(incomingCopies second s:Int))+
    (1-direction h j)*(incomingCopies next h:Int)-(if i = preferredIndex s then 0 else 1)

private def rawUpper (p : Polynomial) : Int := (0 :: p.map Prod.fst).max (by simp)

private theorem degreeLE_rawUpper (p : Polynomial) : DegreeLE (ofPolynomial p) (rawUpper p) := by
  apply degreeLE_ofPolynomial
  intro term mem
  exact List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨term,mem,rfl⟩))

private theorem ordinary_allowance (second next : Bool) (different : second ≠ next)
    (s h : Sign) (i j : Fin 3) :
    let sign := if second then Sign.negative else Sign.positive
    let d := bridgeDegree sign (preferredIndex s) (preferredIndex h)
    rawUpper (rawBridge sign i j) ≤ transferAllowance second next s h d i j := by
  cases second <;> cases next
  · exact False.elim (different rfl)
  · cases s <;> cases h <;> rcases fin_three i with rfl | rfl | rfl <;>
      rcases fin_three j with rfl | rfl | rfl <;> decide +kernel
  · cases s <;> cases h <;> rcases fin_three i with rfl | rfl | rfl <;>
      rcases fin_three j with rfl | rfl | rfl <;> decide +kernel
  · exact False.elim (different rfl)

private theorem reference_allowance (last first : Bool) (s h : Sign) (i j : Fin 3)
    (compatible : last = false ∧ first = true → s ≠ h) :
    let d := referenceDegree last first (preferredIndex s) (preferredIndex h)
    rawUpper (rawReferenceBridge last first i j) ≤ transferAllowance last first s h d i j := by
  cases last <;> cases first <;> cases s <;> cases h <;>
    first | exact False.elim (compatible ⟨rfl,rfl⟩ rfl) |
      (rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel)

/-- Exact ordinary transfer bounds for the asymmetric split. -/
theorem ordinary_leading_bounds (second next : Bool) (different : second ≠ next) (s h : Sign) :
    let a := bridge (if second then .negative else .positive)
    ∃ d : Int, 0 ≤ d ∧ (∀ i j, DegreeLE (a i j) (transferAllowance second next s h d i j)) ∧
      DegreeLE (a (preferredIndex s) (preferredIndex h)) d ∧
      laurentCoefficient (a (preferredIndex s) (preferredIndex h)) d ≠ 0 := by
  let sg : Sign := if second then .negative else .positive
  let d := bridgeDegree sg (preferredIndex s) (preferredIndex h)
  have exactCorner := bridge_degree_corner sg (preferredIndex_outside s) (preferredIndex_outside h)
  refine ⟨d,?_,fun i j => (degreeLE_rawUpper _).mono (ordinary_allowance second next different s h i j),
    exactCorner.1,exactCorner.2⟩
  cases second <;> cases s <;> cases h <;> decide

/-- Exact reference transfer bounds for the asymmetric split. -/
theorem reference_leading_bounds (last first : Bool) (s h : Sign)
    (compatible : last = false ∧ first = true → s ≠ h) :
    let a := referenceBridge last first
    ∃ d : Int, 2 ≤ d ∧ (∀ i j, DegreeLE (a i j) (transferAllowance last first s h d i j)) ∧
      DegreeLE (a (preferredIndex s) (preferredIndex h)) d ∧
      laurentCoefficient (a (preferredIndex s) (preferredIndex h)) d ≠ 0 := by
  have injective : Function.Injective preferredIndex := by
    intro a b eq
    cases a <;> cases b <;> simp_all [preferredIndex]
  have corner := reference_degree_corner last first (preferredIndex_outside s) (preferredIndex_outside h)
    (fun orient eq => compatible orient (injective eq))
  refine ⟨referenceDegree last first (preferredIndex s) (preferredIndex h),?_,
    fun i j => (degreeLE_rawUpper _).mono (reference_allowance last first s h i j compatible),corner.1,corner.2⟩
  cases last <;> cases first <;> cases s <;> cases h <;> decide

/-- The selected ordinary bridge degree before applying the run powers. -/
def ordinaryBridgeDegree (second : Bool) (s h : Sign) : Int :=
  bridgeDegree (if second then .negative else .positive) (preferredIndex s) (preferredIndex h)

-- Finite coefficient evaluations reuse the normalized entries instead
-- of reconstructing the word matrices on every bridge lookup.
private def positiveBridgeTable : Vector (Vector Polynomial 3) 3 := #v[
  #v[[(0,1),(1,-1)],[(0,1),(2,1)],[(0,-1),(1,1)]],
  #v[[(1,-1),(2,2),(3,-1)],[(1,-1),(3,1)],[(0,1),(1,-2),(2,1)]],
  #v[[(2,-1),(3,1)],[(1,-1),(3,-1)],[(0,1),(1,-1)]]]

private def negativeBridgeTable : Vector (Vector Polynomial 3) 3 := #v[
  #v[[(1,-1),(2,1)],[(-1,-1),(1,-1)],[(-1,1),(0,-1)]],
  #v[[(0,1),(1,-2),(2,1)],[(-1,1),(1,-1)],[(-1,-1),(0,2),(1,-1)]],
  #v[[(1,1),(2,-1)],[(0,1),(2,1)],[(1,-1),(2,1)]]]

private def forwardReferenceTable : Vector (Vector Polynomial 3) 3 := #v[
  #v[[(1,1),(2,-1),(3,1),(4,-1)],[(1,1),(2,1),(3,1),(4,1)],[(2,-1),(4,1)]],
  #v[[(1,-1),(2,1),(3,1),(4,-1)],[(1,-2),(2,1),(4,1)],[(1,1),(2,-1),(3,-1),(4,1)]],
  #v[[(2,-1),(4,1)],[(1,-1),(2,-1),(3,-1),(4,-1)],[(1,1),(2,-1),(3,1),(4,-1)]]]

private def firstReferenceTable : Vector (Vector Polynomial 3) 3 := #v[
  #v[[(3,1),(4,-1)],[(2,1),(4,1)],[(3,-1),(4,1)]],
  #v[[(2,-1),(3,2),(4,-1)],[(1,-1),(3,1)],[(1,1),(2,-2),(3,1)]],
  #v[[(3,-1),(4,1)],[(1,-1),(3,-1)],[(1,1),(2,-1)]]]

private def bridgeEntry (s : Sign) (i j : Fin 3) : Polynomial :=
  ((if s = .positive then positiveBridgeTable else negativeBridgeTable).get i).get j

private theorem bridgeEntry_eq (s : Sign) (i j : Fin 3) : bridgeEntry s i j = rawBridge s i j := by
  cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private def referenceBridgeEntry (last first : Bool) (i j : Fin 3) : Polynomial :=
  if first then rawReferenceBridge last first i j
  else ((if last then forwardReferenceTable else firstReferenceTable).get i).get j

private theorem referenceBridgeEntry_eq (last first : Bool) (i j : Fin 3) :
    referenceBridgeEntry last first i j = rawReferenceBridge last first i j := by
  cases last <;> cases first <;> try rfl
  all_goals rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

/-- A computable coefficient of the cleared bridge between eigenbases. -/
def bridgeCoefficient (s : Sign) (i j : Fin 3) (degree : Int) : Int := coefficient (bridgeEntry s i j) degree

theorem bridgeCoefficient_eq (s : Sign) (i j : Fin 3) (degree : Int) :
    bridgeCoefficient s i j degree = laurentCoefficient (bridge s i j) degree := by
  rw [bridgeCoefficient,bridgeEntry_eq]
  exact (congrFun (laurentCoefficient_ofPolynomial _) degree).symm

/-- A computable coefficient of the cleared bridge through the reference. -/
def referenceBridgeCoefficient (last first : Bool) (i j : Fin 3) (degree : Int) : Int :=
  coefficient (referenceBridgeEntry last first i j) degree

theorem referenceBridgeCoefficient_eq (last first : Bool) (i j : Fin 3) (degree : Int) :
    referenceBridgeCoefficient last first i j degree = laurentCoefficient (referenceBridge last first i j) degree := by
  rw [referenceBridgeCoefficient,referenceBridgeEntry_eq]
  exact (congrFun (laurentCoefficient_ofPolynomial _) degree).symm

/-- The sparse Laurent entry of the cleared bridge between eigenbases. -/
def bridgePolynomial (s : Sign) (i j : Fin 3) : Polynomial := bridgeEntry s i j

theorem bridgePolynomial_eq (s : Sign) (i j : Fin 3) :
    ofPolynomial (bridgePolynomial s i j) = bridge s i j := by
  rw [bridgePolynomial,bridgeEntry_eq]
  rfl

/-- The sparse Laurent entry of the cleared reference bridge. -/
def referenceBridgePolynomial (last first : Bool) (i j : Fin 3) : Polynomial :=
  referenceBridgeEntry last first i j

theorem referenceBridgePolynomial_eq (last first : Bool) (i j : Fin 3) :
    ofPolynomial (referenceBridgePolynomial last first i j) = referenceBridge last first i j := by
  rw [referenceBridgePolynomial,referenceBridgeEntry_eq]
  rfl

private def twoCopyAllowance (second next : Bool) (s h : Sign) (d : Int) (i j : Fin 3) : Int :=
  d+(1-direction s i)*(2-(incomingCopies second s:Int))+(1-direction h j)*(incomingCopies next h:Int)

/-- Two copies suffice for the ordinary edge's degree bound, with ties
allowed in both rows and columns. -/
theorem ordinary_twoCopy_upper (second : Bool) (s h : Sign) (i j : Fin 3) :
    DegreeLE (bridge (if second then .negative else .positive) i j)
      (ordinaryBridgeDegree second s h+(1-direction s i)*(2-(incomingCopies second s:Int))+
        (1-direction h j)*(incomingCopies (!second) h:Int)) := by
  apply (degreeLE_rawUpper _).mono
  change rawUpper (rawBridge (if second then .negative else .positive) i j) ≤
    twoCopyAllowance second (!second) s h (ordinaryBridgeDegree second s h) i j
  cases second <;> cases s <;> cases h <;>
    rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

/-- The same two-copy bound holds for the closing bridge of an alternating
factor that begins with the first generator and ends with the second. -/
theorem forwardClosing_twoCopy_upper (s h : Sign) (i j : Fin 3) :
    DegreeLE (referenceBridge true false i j)
      (4+(1-direction s i)*(2-(incomingCopies true s:Int))+(1-direction h j)*(incomingCopies false h:Int)) := by
  apply (degreeLE_rawUpper _).mono
  change rawUpper (rawReferenceBridge true false i j) ≤ twoCopyAllowance true false s h 4 i j
  cases s <;> cases h <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

/-- The selected upper degree for the closing bridge into the first
basis when both adjacent runs have at least two copies. -/
def upperClosingDegreeToFirst (last : Bool) (s h : Sign) : Int :=
  if !last && s = .positive && h = .positive then 2 else 4

/-- The upper bridge allowance applies whether the last run uses the
first generator or the second. -/
theorem closing_to_first_twoCopy_upper (last : Bool) (s h : Sign) (i j : Fin 3) :
    DegreeLE (referenceBridge last false i j)
      (upperClosingDegreeToFirst last s h+(1-direction s i)*(2-(incomingCopies last s:Int))+
        (1-direction h j)*(incomingCopies false h:Int)) := by
  cases last
  · apply (degreeLE_rawUpper _).mono
    cases s <;> cases h <;>
      rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel
  · exact forwardClosing_twoCopy_upper s h i j

/-- Every preferred-pair ordinary bridge has nonnegative degree. -/
theorem ordinaryBridgeDegree_nonneg (second : Bool) (s h : Sign) : 0 ≤ ordinaryBridgeDegree second s h := by
  cases second <;> cases s <;> cases h <;> decide

/-- Invert the Laurent variable entrywise in a cleared transfer. -/
def reciprocalMatrix (a : Matrix Laurent) : Matrix Laurent := fun i j => reciprocal (a i j)

theorem reciprocalMatrix_mul (a b : Matrix Laurent) :
    reciprocalMatrix (mul a b) = mul (reciprocalMatrix a) (reciprocalMatrix b) := by
  funext i j
  simp [reciprocalMatrix,mul,reciprocal_add,reciprocal_mul]

theorem reciprocalMatrix_trace (a : Matrix Laurent) :
    reciprocal (trace a) = trace (reciprocalMatrix a) := by
  simp [reciprocalMatrix,trace,reciprocal_add]

theorem reciprocalMatrix_scale (p : Laurent) (a : Matrix Laurent) :
    reciprocalMatrix (scale p a) = scale (reciprocal p) (reciprocalMatrix a) := by
  funext i j
  exact reciprocal_mul _ _

theorem reciprocalMatrix_identity : reciprocalMatrix identity = identity := by
  funext i j
  by_cases same : i=j <;> simp [reciprocalMatrix,identity,same,reciprocal_one] <;> rfl

theorem reciprocalMatrix_diagonalPower (s : Sign) (n : Nat) :
    reciprocalMatrix (diagonalPower s n) = diagonalPower s.flip n := by
  funext i j
  by_cases same : i=j
  · subst j
    have dir : -(direction s i*(n:Int)) = direction s.flip i*n := by
      cases s <;> simp [direction,Sign.flip,Sign.exponent,Int.neg_mul]
    simp [reciprocalMatrix,diagonalPower,diagonal,reciprocal_monomial,dir]
  · simp [reciprocalMatrix,diagonalPower,diagonal,same]
    rfl

/-- Copies assigned to the incoming bridge when following lower degrees. -/
def lowerIncomingCopies (second : Bool) (s : Sign) : Nat :=
  (if second then 0 else 1)+(if s = .positive then 1 else 0)

/-- Degree of the preferred pair in the reciprocal ordinary bridge. -/
def reciprocalOrdinaryDegree (second : Bool) (s h : Sign) : Int :=
  if second then (if s = .positive ∧ h = .negative then 1 else -1)
  else (if s = .negative ∧ h = .positive then -2 else 0)

/-- Degree of the preferred pair in the reciprocal closing bridge for
factors beginning with the first generator and ending with the second. -/
def reciprocalClosingDegree (s h : Sign) : Int := if s = h then -1 else -2

/-- The reciprocal ordinary bridge admits a two-copy degree bound with
both rows and columns allowed to tie. -/
theorem ordinary_reciprocal_twoCopy_upper (second : Bool) (s h : Sign) (i j : Fin 3) :
    DegreeLE (reciprocal (bridge (if second then .negative else .positive) i j))
      (reciprocalOrdinaryDegree second s h+(1-direction s.flip i)*(2-(lowerIncomingCopies second s:Int))+
        (1-direction h.flip j)*(lowerIncomingCopies (!second) h:Int)) := by
  rw [bridge,liftMatrix,reciprocal_ofPolynomial]
  apply degreeLE_ofPolynomial
  cases second <;> cases s <;> cases h <;>
    rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

/-- The corresponding two-copy bound for the reciprocal closing bridge. -/
theorem forwardClosing_reciprocal_twoCopy_upper (s h : Sign) (i j : Fin 3) :
    DegreeLE (reciprocal (referenceBridge true false i j))
      (reciprocalClosingDegree s h+(1-direction s.flip i)*(2-(lowerIncomingCopies true s:Int))+
        (1-direction h.flip j)*(lowerIncomingCopies false h:Int)) := by
  rw [referenceBridge,liftMatrix,reciprocal_ofPolynomial]
  apply degreeLE_ofPolynomial
  cases s <;> cases h <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

/-- The reciprocal closing degree into the first basis, for either
generator of the last run. -/
def reciprocalClosingDegreeToFirst (last : Bool) (s h : Sign) : Int :=
  if last then reciprocalClosingDegree s h
  else if h = .negative then -1 else if s = .positive then -2 else -3

/-- The reciprocal closing bridge allowance into the first basis. -/
theorem closing_to_first_reciprocal_twoCopy_upper (last : Bool) (s h : Sign) (i j : Fin 3) :
    DegreeLE (reciprocal (referenceBridge last false i j))
      (reciprocalClosingDegreeToFirst last s h+(1-direction s.flip i)*(2-(lowerIncomingCopies last s:Int))+
        (1-direction h.flip j)*(lowerIncomingCopies false h:Int)) := by
  cases last
  · rw [referenceBridge,liftMatrix,reciprocal_ofPolynomial]
    apply degreeLE_ofPolynomial
    cases s <;> cases h <;>
      rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel
  · exact forwardClosing_reciprocal_twoCopy_upper s h i j

/-- The reciprocal basis factor has upper degree zero. -/
theorem reciprocal_basisFactor_bound : DegreeLE (reciprocal basisFactor) 0 := by
  rw [basisFactor_sparse,reciprocal_ofPolynomial]
  apply degreeLE_ofPolynomial
  decide +kernel

/-- The positive reference preceded by a first-generator power. -/
def firstRemainderWord (s : Sign) (n : Nat) : BraidWord 3 :=
  (List.replicate n (foldKernelFirstWord s)).flatten ++ fifthPowerReferenceSeed .positive

private def rawRemainderBridge (s : Sign) (n : Nat) : RawMatrix :=
  rawMatMul
    (rawMatMul (rawRunDualBasis true) (rawWord (List.replicate n (foldKernelFirstWord s)).flatten))
    (rawMatMul (rawWord (fifthPowerReferenceSeed .positive)) (rawRunBasis false))

/-- The closing transition absorbs the residual first-generator run. -/
def remainderBridge (s : Sign) (n : Nat) : Matrix Laurent := liftMatrix (rawRemainderBridge s n)

theorem remainderBridge_eq (s : Sign) (n : Nat) :
    mul (runDualBasis true) (mul (wordMatrix (firstRemainderWord s n)) (runBasis false)) =
      remainderBridge s n := by
  rw [firstRemainderWord,wordMatrix_append]
  simp [remainderBridge,rawRemainderBridge,liftMatrix_mul,runDualBasis,runBasis,wordMatrix,mul_assoc]

private def remainderDegree (s : Sign) (n : Nat) (i j : Fin 3) : Int := rawUpper (rawRemainderBridge s n i j)

/-- Closing through a residual exponent of magnitude one or two obeys
the same split bounds as the ordinary reference transfer. -/
theorem remainder_leading_bounds (tail : Sign) (n : Nat) (short : n = 1 ∨ n = 2) (s h : Sign) :
    let a := remainderBridge tail n
    ∃ d : Int, 2 ≤ d ∧ (∀ i j, DegreeLE (a i j) (transferAllowance true false s h d i j)) ∧
      DegreeLE (a (preferredIndex s) (preferredIndex h)) d ∧
      laurentCoefficient (a (preferredIndex s) (preferredIndex h)) d ≠ 0 := by
  let d := remainderDegree tail n (preferredIndex s) (preferredIndex h)
  refine ⟨d,?_,?_,degreeLE_rawUpper _,?_⟩
  · rcases short with rfl | rfl <;> cases tail <;> cases s <;> cases h <;> decide +kernel
  · intro i j
    apply (degreeLE_rawUpper _).mono
    rcases short with rfl | rfl <;> cases tail <;> cases s <;> cases h <;>
      rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel
  · change laurentCoefficient (ofPolynomial (rawRemainderBridge tail n (preferredIndex s) (preferredIndex h))) d ≠ 0
    rw [laurentCoefficient_ofPolynomial]
    rcases short with rfl | rfl <;> cases tail <;> cases s <;> cases h <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
