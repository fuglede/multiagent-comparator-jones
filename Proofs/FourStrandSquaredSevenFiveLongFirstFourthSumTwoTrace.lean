import Proofs.FourStrandSquaredSevenFiveLongFirstFourthSumTwoCurve
import Proofs.FourStrandThirdTraceTransfer
import Proofs.IntegerPolynomialHorner

/-! The third derivative is strictly negative on each sum-two curve. -/

namespace Jones.TL₄.FoldKernelTransfer

open HornerPolynomial (CoefficientLength coefficientLength)

/-- The signed runs for equal first and fourth single squares and
normalized first-generator sum two. -/
def firstFourthSumTwoRuns [Add K] [Sub K] [Mul K] (k : Int → K) (s z : Int) (c f : K) :
    List (Bool × K) :=
  let b := k 0-(k 1+c+k 2*f)
  [(false,k s),(true,k s*b),(false,k s*c),(true,k s),
    (false,k s*(k 1-c)),(true,k s*f),
    (false,k (if s=1 then z else 1-z)+k s*(b+k 1+f-k 2))]

-- Coefficients in ascending degree in -3-C. The factorization below
-- proves that their value is minus the third derivative times (5-2*z)^4.
private def positiveCoefficients (z : Int) : List Int :=
  if z=0 then
    [34170937344,206304454656,487475822592,566241753600,356327506944,127794585600,
      26143285248,2841772032,127401984]
  else
    [538605821952,1662579468288,2186903328768,1599916810752,712043965440,197546729472,
      33406525440,3153199104,127401984]

private def evaluateCoefficients [Add K] [Mul K] (k : Int → K) (x : K) : List Int → K
  | [] => k 0
  | a::rest => k a+x*evaluateCoefficients k x rest

private theorem map_evaluateCoefficients [Add A] [Mul A] [Add K] [Mul K]
    (map : A → K) (cA : Int → A) (cK : Int → K) (map_const : ∀ n, map (cA n) = cK n)
    (map_add : ∀ x y, map (x+y) = map x+map y) (map_mul : ∀ x y, map (x*y) = map x*map y)
    (x : A) (p : List Int) :
    map (evaluateCoefficients cA x p) = evaluateCoefficients cK (map x) p := by
  induction p with
  | nil => exact map_const 0
  | cons a rest ih => simp only [evaluateCoefficients,map_const,map_add,map_mul,ih]

private theorem evaluateCoefficients_eq (x : Int) (p : List Int) :
    evaluateCoefficients id x p = (HornerPolynomial.mk p).eval x := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    change a+x*evaluateCoefficients id x rest = a+x*(HornerPolynomial.mk rest).eval x
    rw [ih]

private theorem positiveCoefficients_pos (z x : Int) (nonneg : 0 ≤ x) :
    0 < evaluateCoefficients id x (positiveCoefficients z) := by
  rw [evaluateCoefficients_eq]
  by_cases zZero : z=0 <;> simp only [positiveCoefficients,zZero,ite_true,ite_false] <;>
    apply HornerPolynomial.eval_pos_of_coefficients _ _ _ nonneg <;> decide

private def curveDifference [Add K] [Sub K] [Mul K] (k : Int → K) (s z r : Int) (u : K) : K :=
  let c := firstFourthSumTwoThird k z r u
  let f := firstFourthSumTwoSixth k z r u
  k (-((5-2*z)^4))*ThirdTraceJet.traceThird k (firstFourthSumTwoRuns k s z c f)-
    evaluateCoefficients k (k (-3)-c) (positiveCoefficients z)

private theorem map_curveDifference [Add A] [Sub A] [Mul A] [Add K] [Sub K] [Mul K]
    (map : A → K) (cA : Int → A) (cK : Int → K) (map_const : ∀ n, map (cA n) = cK n)
    (map_add : ∀ x y, map (x+y) = map x+map y) (map_sub : ∀ x y, map (x-y) = map x-map y)
    (map_mul : ∀ x y, map (x*y) = map x*map y) (s z r : Int) (u : A) :
    map (curveDifference cA s z r u) = curveDifference cK s z r (map u) := by
  unfold curveDifference
  rw [map_sub,map_mul,map_const]
  simp [ThirdTraceJet.map_traceThird map cA cK map_const map_add map_sub map_mul,
    map_evaluateCoefficients map cA cK map_const map_add map_mul,
    firstFourthSumTwoRuns,firstFourthSumTwoThird,firstFourthSumTwoSixth,map_const,map_add,map_sub,map_mul]

private def variablePolynomial : HornerPolynomial := ⟨[0,1]⟩

@[simp] private theorem eval_variablePolynomial (x : Int) : variablePolynomial.eval x = x := by
  change 0+x*(1+x*0)=x
  simp

private theorem eval_curveDifference (x s z r : Int) (u : HornerPolynomial) :
    (curveDifference HornerPolynomial.const s z r u).eval x = curveDifference id s z r (u.eval x) :=
  map_curveDifference (HornerPolynomial.eval x) HornerPolynomial.const id
    (HornerPolynomial.eval_const x) (HornerPolynomial.eval_add x) (HornerPolynomial.eval_sub x)
    (HornerPolynomial.eval_mul x) s z r u

private theorem length_curveDifference (s z r : Int) (u : HornerPolynomial) :
    coefficientLength (curveDifference HornerPolynomial.const s z r u) =
      curveDifference CoefficientLength.const s z r (coefficientLength u) :=
  map_curveDifference coefficientLength HornerPolynomial.const CoefficientLength.const
    HornerPolynomial.coefficientLength_const HornerPolynomial.coefficientLength_add
    HornerPolynomial.coefficientLength_sub HornerPolynomial.coefficientLength_mul s z r u

private def curveLength (s z r : Int) : Nat := (curveDifference CoefficientLength.const s z r ⟨2⟩).size

private def checkCurve (s z r : Int) : Bool :=
  (List.range (curveLength s z r)).all fun u => curveDifference id s z r u == 0

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8000 in
private theorem checkCurve_eq (s z r : Int) (sign : s=1 ∨ s= -1) (origin : FirstFourthSumTwoOrigin z r) :
    checkCurve s z r = true := by
  rcases sign with rfl | rfl <;>
    rcases origin with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> decide +kernel

attribute [local irreducible] curveDifference

private theorem curveDifference_zero (s z r u : Int) (sign : s=1 ∨ s= -1) (origin : FirstFourthSumTwoOrigin z r) :
    curveDifference id s z r u = 0 := by
  let p := curveDifference HornerPolynomial.const s z r variablePolynomial
  have size : p.coefficients.length = curveLength s z r := by
    change (coefficientLength p).size = curveLength s z r
    dsimp only [p]
    rw [length_curveDifference]
    rfl
  have checked := checkCurve_eq s z r sign origin
  have zeros (i : Nat) (hi : i<curveLength s z r) : p.eval i=0 := by
    have sample := eq_of_beq (List.all_eq_true.mp checked i (List.mem_range.mpr hi))
    simpa only [p,eval_curveDifference,eval_variablePolynomial] using sample
  have atU := HornerPolynomial.eval_eq_zero_of_initial p (curveLength s z r) (Nat.le_of_eq size) zeros u
  simpa only [p,eval_curveDifference,eval_variablePolynomial] using atU

/-- The third derivative is strictly negative on the integral sum-two curves. -/
theorem firstFourthSumTwo_traceThird_neg (s z r u : Int) (sign : s=1 ∨ s= -1)
    (origin : FirstFourthSumTwoOrigin z r) (nonneg : 0 ≤ u) :
    ThirdTraceJet.traceThird id (firstFourthSumTwoRuns id s z
      (firstFourthSumTwoThird id z r u) (firstFourthSumTwoSixth id z r u)) < 0 := by
  apply Classical.byContradiction
  intro traceNonnegative
  have cShift : 0 ≤ -3-firstFourthSumTwoThird id z r u := by
    rcases origin with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ <;>
      simp [firstFourthSumTwoThird] <;> omega
  have scale : -((5-2*z)^4) ≤ 0 := by
    rcases origin with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have product := Int.mul_nonpos_of_nonpos_of_nonneg scale (Int.le_of_not_gt traceNonnegative)
  have pos := positiveCoefficients_pos z _ cShift
  have equation := curveDifference_zero s z r u sign origin
  simp only [curveDifference,id_eq] at equation
  omega

end Jones.TL₄.FoldKernelTransfer
