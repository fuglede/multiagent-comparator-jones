import Proofs.FourStrandSquaredSevenSecondCore
import Proofs.IntegerSignPolynomial
import Proofs.IntegerPolynomialHorner

/-! A quadratic discriminant for equal second and fourth single squares. -/

namespace Jones.TL₄.FoldKernelTransfer.FourLongSecondFourthTerminal

open IntegerSignPolynomial Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- After normalization, the two short second-generator exponents are
both one. The alternating difference fixes the first-generator sum. -/
def core [Add K] [Sub K] [Mul K] (k : Int → K) (a f : K) (z g : Int) : K :=
  let x := f+k (2+z-g)
  let c := k (-2)*a-f*x
  forwardSevenSecondCore k a (k 1) c (k 1) x f (k z)

private def coefficients [Add K] [Sub K] [Mul K] (k : Int → K) (f : K) (z g : Int) : K × K × K :=
  let base := core k (k 0) f z g
  let pos := core k (k 1) f z g
  let neg := core k (k (-1)) f z g
  (pos+neg-k 2*base,pos-neg,k 2*base)

private def polynomial (f z g : Int) : HornerPolynomial :=
  let (m,l,n) := coefficients id f z g
  ⟨[n,l,m]⟩

private def gap [Add K] [Sub K] [Mul K] (k : Int → K) (f : K) (z g : Int) : K :=
  let (m,l,n) := coefficients k f z g
  k 4*m*n-l*l

set_option maxHeartbeats 600000 in
private theorem polynomial_identity (a f z g : Int) :
    (polynomial f z g).eval a = 2*core id a f z g := by
  rw [polynomial]
  simp only [coefficients,HornerPolynomial.eval_quadratic,core,forwardSevenSecondCore,id_eq]
  grind only

private theorem gap_nonpos (a f z g : Int) (root : core id a f z g=0) :
    gap id f z g ≤ 0 := by
  generalize h : coefficients id f z g=data
  obtain ⟨m,l,n⟩ := data
  have equation : (m*a+l)*a+n=0 := by
    have same := polynomial_identity a f z g
    rwa [polynomial,h,HornerPolynomial.eval_quadratic,root,Int.mul_zero] at same
  have square : (2*m*a+l)*(2*m*a+l)+(4*m*n-l*l)=4*m*((m*a+l)*a+n) := by grind only
  rw [equation,Int.mul_zero] at square
  have nonneg : 0 ≤ (2*m*a+l)*(2*m*a+l) := by
    simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using Int.sq_nonneg (2*m*a+l)
  rw [gap,h]
  change 4*m*n-l*l ≤ 0
  omega

private theorem eval_gap (u : Nat → Int) (f : IntegerSignPolynomial) (z g : Int) :
    (gap const f z g).eval u=gap id (f.eval u) z g := by
  simp only [gap,coefficients,core,forwardSevenSecondCore,eval_const,eval_add,eval_sub,eval_mul,id_eq]

def long (a f z g : Int) : Bool :=
  let x := f+2+z-g
  let c := -2*a-f*x
  let e := x-a-c
  3 ≤ a.natAbs && 3 ≤ c.natAbs && 3 ≤ e.natAbs

private def finiteRow (z g f : Int) : Bool :=
  let poly := polynomial f z g
  0 < gap id f z g ||
    (poly.leadingDominates 16 && (List.range 31).all fun n =>
      let a := Int.ofNat n-15
      !long a f z g || poly.eval a != 0)

private def check (z g : Int) : Bool :=
  (gap const (const 3+var 0) z g).positive &&
  (gap const (const (-8)-var 0) z g).positive &&
  (List.range 5).all fun n => finiteRow z g (Int.ofNat n-7)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem checked (z g : Int) (diff : z=0 ∨ z=1) (gBound : -2 ≤ g ∧ g ≤ 3) : check z g=true := by
  have terminals : g= -2 ∨ g= -1 ∨ g=0 ∨ g=1 ∨ g=2 ∨ g=3 := by omega
  rcases diff with rfl | rfl <;> rcases terminals with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

attribute [local irreducible] core gap polynomial coefficients

set_option maxHeartbeats 600000 in
/-- The area-reduced second derivative is nonzero when the four
designated runs are longer than two squares. -/
theorem core_ne (a f z g : Int) (diff : z=0 ∨ z=1) (gBound : -2 ≤ g ∧ g ≤ 3)
    (fLong : f ≤ -3 ∨ 3 ≤ f) (valid : long a f z g=true) :
    core id a f z g ≠ 0 := by
  intro root
  have gapBound := gap_nonpos a f z g root
  have ⟨both,finite⟩ := Bool.and_eq_true_iff.mp (checked z g diff gBound)
  have ⟨positive,negative⟩ := Bool.and_eq_true_iff.mp both
  by_cases low : f ≤ -8
  · have sign := eval_pos_of_positive (fun _ => -8-f) (fun _ => by omega) _ negative
    rw [eval_gap,eval_sub,eval_const,eval_var,show -8-(-8-f)=f by omega] at sign
    omega
  by_cases high : 3 ≤ f
  · have sign := eval_pos_of_positive (fun _ => f-3) (fun _ => by omega) _ positive
    rw [eval_gap,eval_add,eval_const,eval_var,show 3+(f-3)=f by omega] at sign
    omega
  let j := (f+7).toNat
  have jValue : Int.ofNat j=f+7 := by dsimp [j]; omega
  have hit := List.all_eq_true.mp finite j (List.mem_range.mpr (by dsimp [j]; omega))
  rw [show Int.ofNat j-7=f by omega] at hit
  rcases Bool.or_eq_true_iff.mp hit with cut | rows
  · have pos : 0 < gap id f z g := _root_.of_decide_eq_true cut
    omega
  have ⟨dominates,rows⟩ := Bool.and_eq_true_iff.mp rows
  have polyRoot : (polynomial f z g).eval a=0 := by rw [polynomial_identity,root,Int.mul_zero]
  have magnitude := HornerPolynomial.natAbs_lt_of_leadingDominates dominates polyRoot
  let i := (a+15).toNat
  have iValue : Int.ofNat i=a+15 := by dsimp [i]; omega
  have excluded := List.all_eq_true.mp rows i (List.mem_range.mpr (by dsimp [i]; omega))
  change (!long (Int.ofNat i-15) f z g || (polynomial f z g).eval (Int.ofNat i-15) != 0)=true at excluded
  rw [show Int.ofNat i-15=a by omega,valid,polyRoot] at excluded
  contradiction

end Jones.TL₄.FoldKernelTransfer.FourLongSecondFourthTerminal
