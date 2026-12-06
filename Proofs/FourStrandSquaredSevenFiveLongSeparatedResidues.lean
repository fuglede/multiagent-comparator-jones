import Init.Data.Nat.Sqrt.Lemmas
import Proofs.FourStrandSquaredSevenFiveLongSeparatedQuadratic
import Proofs.FourStrandSquaredSevenTwoLong

/-! Reject the finite set of quadratic roots using the trace modulo 65537. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

private def shift (e f : Int) : Int := (e+2)*f-1

/-- Recover the first-to-first seed exponents from normalized quadratic data. -/
def fiveLongSeparatedExponents (s e f z d : Int) (i : Fin 7) : Int :=
  let b := -(2*d+(e+2)*f)
  let originalZ := if s = 1 then z else 1-z
  let g := originalZ+s*(b+d+f-(e+2))
  (#v[s,s*b,s,s*d,s*e,s*f,g])[i.val]

/-- Find the possible integer roots by taking the square root of the discriminant. -/
def fiveLongQuadraticRoots (e f z : Int) : List Int :=
  let A := fiveLongSeparatedSlope id e f z
  let C := fiveLongSeparatedConstant id e f z
  let h := shift e f
  let discriminant := h*h-4*(C/A)
  let r : Int := discriminant.toNat.sqrt
  if C % A = 0 ∧ r*r = discriminant then
    ([r,-r].filter fun t => (t-h)%2 = 0).map fun t => (t-h)/2
  else []

private theorem sqrt_exact (n : Nat) : (n*n).sqrt = n := by
  apply Nat.le_antisymm
  · exact Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (n*n))
  · exact Nat.le_of_lt_succ (Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (n*n)))

theorem fiveLongQuadraticRoots_complete (e d f z : Int)
    (leading : fiveLongSeparatedSlope id e f z ≠ 0)
    (root : fiveLongSeparatedSlope id e f z*d*(d+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0) :
    d ∈ fiveLongQuadraticRoots e f z := by
  let A := fiveLongSeparatedSlope id e f z
  let C := fiveLongSeparatedConstant id e f z
  let h := shift e f
  let q := -d*(d+h)
  let discriminant := h*h-4*(C/A)
  let t := 2*d+h
  let r : Int := discriminant.toNat.sqrt
  have asQuad : A*d*(d+h)+C = 0 := by
    change A*d*(d+(e+2)*f-1)+C = 0 at root
    simpa only [shift,h,Int.add_sub_assoc] using root
  have constant : C = q*A := by
    dsimp only [q]
    grind only
  have remainder : C%A = 0 :=
    Int.emod_eq_zero_of_dvd ⟨q,by rw [constant,Int.mul_comm q A]⟩
  have quotient : C/A = q := by rw [constant,Int.mul_ediv_cancel _ leading]
  have square : t*t = discriminant := by
    change (2*d+h)*(2*d+h) = h*h-4*(C/A)
    rw [quotient]
    dsimp only [q]
    grind only
  have natSquare : t.natAbs*t.natAbs = discriminant.toNat := by
    have equality : ((t.natAbs*t.natAbs : Nat):Int) = discriminant :=
      Int.natAbs_mul_self.trans square
    simpa only [Int.toNat_natCast] using congrArg Int.toNat equality
  have absEq : t.natAbs = discriminant.toNat.sqrt := by rw [← natSquare,sqrt_exact]
  have rSquare : r*r = discriminant := by
    rw [← Int.natCast_mul]
    change ((discriminant.toNat.sqrt*discriminant.toNat.sqrt : Nat):Int) = _
    rw [← absEq,Int.natAbs_mul_self,square]
  change d ∈ if C % A = 0 ∧ r*r = discriminant then
    ([r,-r].filter fun t => (t-h)%2 = 0).map (fun t => (t-h)/2) else []
  rw [ite_eq_left ⟨remainder,rSquare⟩]
  have signs : t = r ∨ t = -r := Int.natAbs_eq_iff.mp absEq
  have even : (t-h)%2 = 0 := by dsimp [t]; omega
  have recover : (t-h)/2 = d := by dsimp [t]; omega
  exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨by simpa using signs,by simp [even]⟩,recover⟩

/-- Normalized exponent parameters and fourth exponents in the bounded rectangle. -/
def fiveLongQuadraticRectangleRoots : List (Int × Int × Int × Int) :=
  (List.range' 3 13).flatMap fun (e : Nat) => (List.range' 3 13).flatMap fun (mag : Nat) =>
    ([0,1] : List Int).flatMap fun z => (fiveLongQuadraticRoots e (-(mag : Int)) z).map fun d =>
      (e,-(mag : Int),z,d)

theorem fiveLongQuadraticRectangleRoots_mem (e f z d : Int)
    (difference : z = 0 ∨ z = 1) (bounds : 3 ≤ e ∧ e < 16 ∧ -16 < f ∧ f ≤ -3)
    (root : fiveLongSeparatedSlope id e f z*d*(d+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0) :
    (e,f,z,d) ∈ fiveLongQuadraticRectangleRoots := by
  obtain ⟨he,upperE,lowerF,hf⟩ := bounds
  have eMem : e.toNat ∈ List.range' 3 13 := List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have fMem : (-f).toNat ∈ List.range' 3 13 := List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have eEq : (e.toNat : Int) = e := Int.toNat_of_nonneg (by omega)
  have fEq : -(((-f).toNat : Nat):Int) = f := by rw [Int.toNat_of_nonneg (by omega),Int.neg_neg]
  have zMem : z ∈ ([0,1] : List Int) := by simpa using difference
  have dMem := fiveLongQuadraticRoots_complete e d f z (Int.ne_of_lt
    (fiveLongSeparatedSlope_negative e f z he hf difference)) root
  refine List.mem_flatMap.mpr ⟨e.toNat,eMem,List.mem_flatMap.mpr ⟨(-f).toNat,fMem,
    List.mem_flatMap.mpr ⟨z,zMem,?_⟩⟩⟩
  rw [eEq,fEq]
  exact List.mem_map.mpr ⟨d,dMem,rfl⟩

private def boundaryCheck : Bool :=
  fiveLongQuadraticRectangleRoots.all fun (e,f,z,d) => ([1,-1] : List Int).all fun s =>
    !sevenSquaredTraceTest65537Table (fiveLongSeparatedExponents s e f z d)

set_option maxHeartbeats 950000 in
set_option maxRecDepth 8192 in
private theorem boundaryCheck_checked : boundaryCheck = true := by decide +kernel

/-- All possible roots in the bounded rectangle fail the standard trace. -/
theorem fiveLongSeparated_trace_rejects_root (s e f z d : Int) (sign : s = 1 ∨ s = -1)
    (difference : z = 0 ∨ z = 1) (bounds : 3 ≤ e ∧ e < 16 ∧ -16 < f ∧ f ≤ -3)
    (root : fiveLongSeparatedSlope id e f z*d*(d+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0) :
    sevenSquaredTraceTest65537Table (fiveLongSeparatedExponents s e f z d) = false := by
  have mem := fiveLongQuadraticRectangleRoots_mem e f z d difference bounds root
  have sMem : s ∈ ([1,-1] : List Int) := by simpa using sign
  have check := List.all_eq_true.mp boundaryCheck_checked _ mem
  have result := List.all_eq_true.mp check _ sMem
  simpa only [Bool.not_eq_true'] using result

end Jones.TL₄.FoldKernelTransfer
