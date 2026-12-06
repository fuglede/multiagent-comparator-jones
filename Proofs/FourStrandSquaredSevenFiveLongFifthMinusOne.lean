import Proofs.FourStrandSquaredSevenFiveLongFifthNormalize
import Proofs.FourStrandThirdTraceTransfer
import Proofs.IntegerSignPolynomial

/-! The minus-one sum gives four integral curves with positive third derivative. -/

namespace Jones.TL₄.FoldKernelTransfer

open IntegerSignPolynomial Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

private def Origin (z r : Int) : Prop :=
  (z=0 ∧ (r= -5 ∨ r= -6)) ∨ (z=1 ∧ (r= -3 ∨ r= -4))

private def fourth [Sub K] [Mul K] (k : Int → K) (z r : Int) (u : K) : K :=
  k r-k (5-2*z)*u

private def prefixSum [Add K] [Mul K] (k : Int → K) (z r : Int) (u : K) : K :=
  let m := 5-2*z
  k (2*(r+1)*(2*r+m)/m)+k (-(8*r+2*m+4))*u+k (4*m)*u*u

private theorem root_product (p d z : Int) (root : fiveLongFifthOppositeQuadratic id p d (-1) z=0) :
    (5-2*z)*p=2*(d+1)*(2*d+5-2*z) := by
  have factored : fiveLongFifthOppositeQuadratic id p d (-1) z =
      3*(2*(d+1)*(2*d+5-2*z)-(5-2*z)*p) := by
    simp only [fiveLongFifthOppositeQuadratic,id_eq]
    grind only
  rw [factored] at root
  exact (Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp root).resolve_left (by decide))).symm

private theorem fourth_curve (p d z : Int) (diff : z=0 ∨ z=1) (negative : d ≤ -3)
    (root : (5-2*z)*p=2*(d+1)*(2*d+5-2*z)) :
    ∃ r u : Int, Origin z r ∧ 0 ≤ u ∧ d=fourth id z r u := by
  let m := 5-2*z
  let h := d%m
  let q := d/m
  have mPos : 0 < m := by dsimp [m]; omega
  have split : d=h+q*m := (Int.emod_add_ediv_mul d m).symm
  have low : 0 ≤ h := Int.emod_nonneg _ (by omega)
  have high : h < m := Int.emod_lt_of_pos _ mPos
  have rest : 2*(h+1)*(2*h+m)=m*(p-2*q*(4*h+m+2+2*q*m)) := by
    have regroup : 2*d+5-2*z = 2*d+m := by dsimp [m]; omega
    rw [regroup] at root
    rw [split] at root
    grind only
  rcases diff with rfl | rfl
  · have mValue : m=5 := rfl
    rw [mValue] at split rest high
    have residues : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
    rcases residues with h0 | h1 | h2 | h3 | h4
    · refine ⟨-5,-1-q,.inl ⟨rfl,.inl rfl⟩,by omega,?_⟩
      simp only [fourth,id_eq,Int.reduceMul,Int.reduceSub]
      omega
    · rw [h1] at rest; omega
    · rw [h2] at rest; omega
    · rw [h3] at rest; omega
    · refine ⟨-6,-2-q,.inl ⟨rfl,.inr rfl⟩,by omega,?_⟩
      simp only [fourth,id_eq,Int.reduceMul,Int.reduceSub]
      omega
  · have mValue : m=3 := rfl
    rw [mValue] at split rest high
    have residues : h=0 ∨ h=1 ∨ h=2 := by omega
    rcases residues with h0 | h1 | h2
    · refine ⟨-3,-1-q,.inr ⟨rfl,.inl rfl⟩,by omega,?_⟩
      simp only [fourth,id_eq,Int.reduceMul,Int.reduceSub]
      omega
    · rw [h1] at rest; omega
    · refine ⟨-4,-2-q,.inr ⟨rfl,.inr rfl⟩,by omega,?_⟩
      simp only [fourth,id_eq,Int.reduceMul,Int.reduceSub]
      omega

private theorem prefix_curve (p d z r u : Int) (origin : Origin z r) (dValue : d=fourth id z r u)
    (root : (5-2*z)*p=2*(d+1)*(2*d+5-2*z)) : p=prefixSum id z r u := by
  let m := 5-2*z
  have mn : m ≠ 0 := by rcases origin with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [m,h]
  have exactConst : m*(2*(r+1)*(2*r+m)/m)=2*(r+1)*(2*r+m) := by
    rcases origin with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> decide
  have equality : m*(p-prefixSum id z r u)=0 := by
    have regroup : 2*d+5-2*z = 2*d+m := by dsimp [m]; omega
    rw [regroup] at root
    change d=r-m*u at dValue
    rw [dValue] at root
    change m*(p-(2*(r+1)*(2*r+m)/m+(-(8*r+2*m+4))*u+4*m*u*u))=0
    grind only
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp equality).resolve_left mn)

private def trace [Add K] [Sub K] [Mul K] (k : Int → K) (s z r : Int) (u : K) : K :=
  ThirdTraceJet.traceThird k (fiveLongFifthRuns k true s z (prefixSum k z r u) (fourth k z r u) (k (-1)) (k (-1)))

private theorem eval_trace (x : Nat → Int) (s z r : Int) (u : IntegerSignPolynomial) :
    (trace const s z r u).eval x=trace id s z r (u.eval x) := by
  unfold trace
  rw [ThirdTraceJet.map_traceThird (eval x) const id (eval_const x) (eval_add x) (eval_sub x) (eval_mul x)]
  simp [fiveLongFifthRuns,fiveLongFifthInitial,fourth,prefixSum,eval_const,eval_add,eval_sub,eval_mul]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 8192 in
private theorem checked (s z r : Int) (sign : s=1 ∨ s= -1) (origin : Origin z r) :
    (trace const s z r (var 0)).positive = true := by
  rcases sign with rfl | rfl <;>
    rcases origin with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> decide +kernel

/-- The third derivative is strictly positive in every integral row
with normalized sum minus one and negative fourth exponent. -/
theorem fiveLongFifthMinusOne_traceThird_pos (s z p d : Int) (sign : s=1 ∨ s= -1)
    (diff : z=0 ∨ z=1) (negative : d ≤ -3) (root : fiveLongFifthOppositeQuadratic id p d (-1) z=0) :
    0 < ThirdTraceJet.traceThird id (fiveLongFifthRuns id true s z p d (-1) (-1)) := by
  have product := root_product p d z root
  obtain ⟨r,u,origin,nonneg,dValue⟩ := fourth_curve p d z diff negative product
  have pValue := prefix_curve p d z r u origin dValue product
  have pos := eval_pos_of_positive (fun _ => u) (fun _ => nonneg) _ (checked s z r sign origin)
  rw [eval_trace,eval_var] at pos
  rw [pValue,dValue]
  exact pos

end Jones.TL₄.FoldKernelTransfer
