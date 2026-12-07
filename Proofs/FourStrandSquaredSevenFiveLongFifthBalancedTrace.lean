import Proofs.FourStrandThirdTraceTransfer
import Proofs.IntegerPolynomialHorner

/-! Third trace derivative in the balanced first-fifth case. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- The area and second trace equations reduce the balanced first-fifth
case with equal single squares to this one-parameter family. -/
def fiveLongFifthBalancedRuns [Add K] [Sub K] [Mul K] (k : Int → K) (s z : Int) (d : K) :
    List (Bool × K) :=
  [(false,k s),(true,k s*d),(false,k s*(k (-1)-d)),(true,k s*d),(false,k s),
    (true,k (-s)*d),(false,k (if s=1 then z else 1-z)+k s*(k 2*d-k 1))]

private def cubic [Add K] [Sub K] [Mul K] (k : Int → K) (z : Int) (d : K) : K :=
  if z=0 then (k 32*d-k 190)*d*d+k 217*d+k 13
  else (k 32*d-k 162)*d*d+k 61*d-k 3

private def difference [Add K] [Sub K] [Mul K] (k : Int → K) (s z : Int) (d : K) : K :=
  ThirdTraceJet.traceThird k (fiveLongFifthBalancedRuns k s z d)-k 6912*d*d*cubic k z d

private def variablePolynomial : HornerPolynomial := ⟨[0,1]⟩

@[simp] private theorem eval_variablePolynomial (x : Int) : variablePolynomial.eval x = x := by
  change 0+x*(1+x*0)=x
  simp

private theorem eval_difference (x s z : Int) (d : HornerPolynomial) :
    (difference HornerPolynomial.const s z d).eval x = difference id s z (d.eval x) := by
  have transfer := ThirdTraceJet.map_traceThird (HornerPolynomial.eval x) HornerPolynomial.const id
    (HornerPolynomial.eval_const x) (HornerPolynomial.eval_add x) (HornerPolynomial.eval_sub x)
    (HornerPolynomial.eval_mul x) (fiveLongFifthBalancedRuns HornerPolynomial.const s z d)
  unfold difference
  rw [HornerPolynomial.eval_sub,transfer]
  by_cases zZero : z=0 <;>
    simp [fiveLongFifthBalancedRuns,cubic,zZero,HornerPolynomial.eval_const,HornerPolynomial.eval_add,
      HornerPolynomial.eval_sub,HornerPolynomial.eval_mul]

private theorem eval_zero_coeffs (x : Int) (coeffs : List Int) (zero : coeffs.all (· == 0) = true) :
    (HornerPolynomial.mk coeffs).eval x = 0 := by
  induction coeffs with
  | nil => rfl
  | cons c coeffs ih =>
    have both := Bool.and_eq_true_iff.mp zero
    change c+x*(HornerPolynomial.mk coeffs).eval x = 0
    rw [eq_of_beq both.1,ih both.2,Int.mul_zero,Int.zero_add]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8000 in
private theorem difference_coeffs (s z : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) :
    (difference HornerPolynomial.const s z variablePolynomial).coefficients.all (· == 0) = true := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;> decide +kernel

attribute [local irreducible] difference

private theorem difference_zero (s z d : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) :
    difference id s z d = 0 := by
  have zero := eval_zero_coeffs d _ (difference_coeffs s z sign diff)
  change (difference HornerPolynomial.const s z variablePolynomial).eval d = 0 at zero
  simpa only [eval_difference,eval_variablePolynomial] using zero

private def cubicRootCheck (z : Int) (limit : Nat) : Bool :=
  (List.range (limit+1)).all fun d =>
    d < 3 || (cubic id z d != 0 && cubic id z (-(d : Int)) != 0)

private theorem cubic_ne (z d : Int) (diff : z=0 ∨ z=1) (long : d ≤ -3 ∨ 3 ≤ d) :
    cubic id z d ≠ 0 := by
  intro root
  have reject (limit : Nat) (bounded : d.natAbs ≤ limit) (check : cubicRootCheck z limit = true) : False := by
    have notSmall : ¬ d.natAbs < 3 := by omega
    have found := List.all_eq_true.mp check _ (List.mem_range.mpr (by omega : d.natAbs < limit+1))
    simp only [decide_eq_false notSmall,Bool.false_or,Bool.and_eq_true,bne_iff_ne] at found
    by_cases neg : d < 0
    · apply found.2
      have eq : -(d.natAbs : Int) = d := by omega
      rw [eq]
      exact root
    · apply found.1
      have eq : (d.natAbs : Int) = d := by omega
      rw [eq]
      exact root
  rcases diff with rfl | rfl
  · have divides : d ∣ (-13 : Int) := by
      refine ⟨(32*d-190)*d+217,?_⟩
      simp only [cubic,ite_true,id_eq] at root
      have rearrange : d*((32*d-190)*d+217) = (32*d-190)*d*d+217*d := by
        rw [Int.mul_add,Int.mul_comm d ((32*d-190)*d),Int.mul_comm d 217]
      rw [rearrange]
      omega
    exact reject 13 (Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr divides)) (by decide +kernel)
  · have divides : d ∣ (3 : Int) := by
      refine ⟨(32*d-162)*d+61,?_⟩
      simp only [cubic,Int.reduceEq,ite_false,id_eq] at root
      have rearrange : d*((32*d-162)*d+61) = (32*d-162)*d*d+61*d := by
        rw [Int.mul_add,Int.mul_comm d ((32*d-162)*d),Int.mul_comm d 61]
      rw [rearrange]
      omega
    exact reject 3 (Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr divides)) (by decide +kernel)

/-- The third trace derivative is nonzero for both signs and differences
whenever the balanced fourth run has at least three squares. -/
theorem fiveLongFifthBalanced_traceThird_ne (s z d : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1)
    (long : d ≤ -3 ∨ 3 ≤ d) : ThirdTraceJet.traceThird id (fiveLongFifthBalancedRuns id s z d) ≠ 0 := by
  have zero := difference_zero s z d sign diff
  unfold difference at zero
  have factored := Int.sub_eq_zero.mp zero
  simp only [id_eq] at factored
  rw [factored]
  have dn : d ≠ 0 := by omega
  exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) dn) dn) (cubic_ne z d diff long)

end Jones.TL₄.FoldKernelTransfer
