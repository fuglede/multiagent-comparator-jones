import Proofs.FourStrandThirdTraceTransfer
import Proofs.IntegerPolynomialHorner
import Proofs.FourStrandSquaredSevenFiveLongFirstFourthZeroSumArithmetic

/-! The third-derivative factorization for the zero-sum first-fourth case. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- The signed runs in the normalized zero-sum row. -/
def fiveLongFirstFourthZeroSumRuns [Add K] [Sub K] [Mul K] (k : Int → K) (s z : Int) (b f : K) :
    List (Bool × K) :=
  [(false,k s),(true,k s*b),(false,k s*(k (-1)-b)),(true,k s),
    (false,k s*b),(true,k s*f),(false,k (if s=1 then z else 1-z)+k s*(b+k 1+f))]

private def zeroSumCore [Add K] [Sub K] [Mul K] (k : Int → K) (z : Int) (b f : K) : K :=
  k 6912*b*(b+k 1)*fiveLongFirstFourthZeroSumQuadratic k z b f

private def difference [Add K] [Sub K] [Mul K] (k : Int → K) (s z : Int) (b f : K) : K :=
  ThirdTraceJet.traceThird k (fiveLongFirstFourthZeroSumRuns k s z b f)-zeroSumCore k z b f

private theorem map_difference [Add A] [Sub A] [Mul A] [Add K] [Sub K] [Mul K]
    (map : A → K) (cA : Int → A) (cK : Int → K) (map_const : ∀ n, map (cA n) = cK n)
    (map_add : ∀ x y, map (x+y) = map x+map y) (map_sub : ∀ x y, map (x-y) = map x-map y)
    (map_mul : ∀ x y, map (x*y) = map x*map y) (s z : Int) (b f : A) :
    map (difference cA s z b f) = difference cK s z (map b) (map f) := by
  have transfer := ThirdTraceJet.map_traceThird map cA cK map_const map_add map_sub map_mul
    (fiveLongFirstFourthZeroSumRuns cA s z b f)
  unfold difference
  rw [map_sub,transfer]
  simp [fiveLongFirstFourthZeroSumRuns,zeroSumCore,map_const,map_add,map_sub,map_mul,
    map_fiveLongFirstFourthZeroSumQuadratic map cA cK map_const map_add map_sub map_mul]

private def variablePolynomial : HornerPolynomial := ⟨[0,1]⟩

@[simp] private theorem eval_variablePolynomial (x : Int) : variablePolynomial.eval x = x := by
  change 0+x*(1+x*0)=x
  simp

private theorem eval_difference (x s z : Int) (b f : HornerPolynomial) :
    (difference HornerPolynomial.const s z b f).eval x = difference id s z (b.eval x) (f.eval x) :=
  map_difference (HornerPolynomial.eval x) HornerPolynomial.const id
    (HornerPolynomial.eval_const x) (HornerPolynomial.eval_add x) (HornerPolynomial.eval_sub x)
    (HornerPolynomial.eval_mul x) s z b f

-- The coefficient length depends only on the arithmetic operations and
-- the input lengths. Keeping it as a coefficient algebra lets the same
-- transfer compute the two interpolation lengths.
private structure CoefficientLength where
  size : Nat

private instance : Add CoefficientLength := ⟨fun a b => ⟨max a.size b.size⟩⟩
private instance : Sub CoefficientLength := ⟨fun a b => ⟨max a.size b.size⟩⟩
private instance : Mul CoefficientLength := ⟨fun a b =>
  ⟨if a.size=0 then 0 else a.size-1+max 1 b.size⟩⟩

private def lengthConst (_ : Int) : CoefficientLength := ⟨1⟩

private def coefficientLength (p : HornerPolynomial) : CoefficientLength := ⟨p.coefficients.length⟩

private theorem length_difference (s z : Int) (b f : HornerPolynomial) :
    coefficientLength (difference HornerPolynomial.const s z b f) =
      difference lengthConst s z (coefficientLength b) (coefficientLength f) :=
  map_difference coefficientLength HornerPolynomial.const lengthConst (fun _ => rfl)
    (fun p q => congrArg CoefficientLength.mk (HornerPolynomial.coefficients_length_add p q))
    (fun p q => congrArg CoefficientLength.mk (HornerPolynomial.coefficients_length_sub p q))
    (fun p q => congrArg CoefficientLength.mk (HornerPolynomial.coefficients_length_mul p q)) s z b f

private def secondLength (s z : Int) : Nat := (difference lengthConst s z ⟨2⟩ ⟨1⟩).size
private def sixthLength (s z : Int) : Nat := (difference lengthConst s z ⟨1⟩ ⟨2⟩).size

private def checkGrid (s z : Int) : Bool :=
  (List.range (secondLength s z)).all fun b => (List.range (sixthLength s z)).all fun f =>
    difference id s z b f == 0

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8000 in
private theorem checkGrid_eq (s z : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) :
    checkGrid s z = true := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;> decide +kernel

attribute [local irreducible] difference

private theorem difference_zero (s z b f : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) :
    difference id s z b f = 0 := by
  have checked := checkGrid_eq s z sign diff
  have sample (i j : Nat) (hi : i<secondLength s z) (hj : j<sixthLength s z) :
      difference id s z i j=0 := by
    have row := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
    exact eq_of_beq (List.all_eq_true.mp row j (List.mem_range.mpr hj))
  have column (j : Nat) (hj : j<sixthLength s z) : difference id s z b j=0 := by
    let p := difference HornerPolynomial.const s z variablePolynomial (HornerPolynomial.const j)
    have size : p.coefficients.length = secondLength s z := by
      change (coefficientLength p).size = secondLength s z
      dsimp only [p]
      rw [length_difference]
      rfl
    have zeros (i : Nat) (hi : i<secondLength s z) : p.eval i=0 := by
      simpa only [p,eval_difference,eval_variablePolynomial,HornerPolynomial.eval_const] using sample i j hi hj
    have atB := HornerPolynomial.eval_eq_zero_of_initial p (secondLength s z) (Nat.le_of_eq size) zeros b
    simpa only [p,eval_difference,eval_variablePolynomial,HornerPolynomial.eval_const] using atB
  let p := difference HornerPolynomial.const s z (HornerPolynomial.const b) variablePolynomial
  have size : p.coefficients.length = sixthLength s z := by
    change (coefficientLength p).size = sixthLength s z
    dsimp only [p]
    rw [length_difference]
    rfl
  have zeros (j : Nat) (hj : j<sixthLength s z) : p.eval j=0 := by
    simpa only [p,eval_difference,HornerPolynomial.eval_const,eval_variablePolynomial] using column j hj
  have atF := HornerPolynomial.eval_eq_zero_of_initial p (sixthLength s z) (Nat.le_of_eq size) zeros f
  simpa only [p,eval_difference,HornerPolynomial.eval_const,eval_variablePolynomial] using atF

/-- The factorization of the third derivative in the zero-sum row. -/
theorem fiveLongFirstFourthZeroSum_traceThird (s z b f : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) :
    ThirdTraceJet.traceThird id (fiveLongFirstFourthZeroSumRuns id s z b f) =
      6912*b*(b+1)*fiveLongFirstFourthZeroSumQuadratic id z b f := by
  apply Int.sub_eq_zero.mp
  simpa only [difference,zeroSumCore,id_eq] using difference_zero s z b f sign diff

end Jones.TL₄.FoldKernelTransfer
