import Proofs.FourStrandLongKernelRuns
import Proofs.AffineLaurent

/-! Exact Laurent trace of alternating runs with affine signed exponents. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind SparseLaurent LaurentCornerMatrix
open AffineLaurent (Terms Exponent specialize specialize_add specialize_mul specialize_shift degree_scale)
attribute [local instance] Lean.Grind.Ring.intCast

private def fullCycle (firstSide : Bool) (r : KernelRun) : List KernelRun → Matrix Laurent
  | [] => mul (diagonalPower r.sign r.copies) (referenceBridge r.second firstSide)
  | n::rest => mul (diagonalPower r.sign r.copies)
      (mul (bridge (if r.second then .negative else .positive)) (fullCycle firstSide n rest))

private def blocks : List KernelRun → Matrix Laurent
  | [] => identity
  | r::rest => mul (mul (mul (runBasis r.second) (diagonalPower r.sign r.copies)) (runDualBasis r.second))
      (blocks rest)

private theorem fullCycle_eq (firstSide : Bool) (r : KernelRun) (rest : List KernelRun)
    (alt : Alternating r rest) :
    fullCycle firstSide r rest = mul (diagonalPower r.sign r.copies)
      (mul (runDualBasis r.second) (mul (blocks rest)
        (mul (wordMatrix (fifthPowerReferenceSeed .positive)) (runBasis firstSide)))) := by
  induction alt with
  | @last r => rw [fullCycle,blocks,identity_mul,runReferenceBridge]
  | @next r n rest different _ ih =>
    rw [fullCycle,blocks,ih,← runBridge _ _ different]
    simp only [mul_assoc]

private theorem blocks_eq (rs : List KernelRun) :
    blocks rs = scale (basisFactor^rs.length) (wordMatrix (kernelRunsWord rs)) := by
  induction rs with
  | nil =>
    simp [blocks,kernelRunsWord,wordMatrix_nil,Semiring.pow_zero]
    funext i j
    exact (Semiring.one_mul _).symm
  | cons r rs ih =>
    have single : mul (mul (runBasis r.second) (diagonalPower r.sign r.copies)) (runDualBasis r.second) =
        scale basisFactor (wordMatrix r.word) := by
      rw [← power_basis,mul_assoc,runBasis_cancel,scale_mul_right,mul_identity]
      rfl
    rw [blocks,single,ih,scale_mul_left,scale_mul_right,kernelRunsWord,wordMatrix_append,
      List.length_cons,Semiring.pow_succ]
    funext i j
    simp only [scale]
    grind only

private theorem fullCycle_trace (r : KernelRun) (rest : List KernelRun) (alt : Alternating r rest) :
    trace (fullCycle r.second r rest) =
      basisFactor^(r::rest).length*trace (wordMatrix (kernelRunsSeed (r::rest))) := by
  rw [fullCycle_eq _ _ _ alt]
  rw [← mul_assoc (blocks rest),← mul_assoc (runDualBasis r.second),← mul_assoc (diagonalPower r.sign r.copies),
    trace_mul_comm _ (runBasis r.second)]
  rw [show mul (runBasis r.second)
    (mul (diagonalPower r.sign r.copies) (mul (runDualBasis r.second)
      (mul (blocks rest) (wordMatrix (fifthPowerReferenceSeed .positive))))) =
    mul (blocks (r::rest)) (wordMatrix (fifthPowerReferenceSeed .positive)) by
      simp [blocks,mul_assoc]]
  rw [blocks_eq,scale_mul_left,trace_scale,kernelRunsSeed,wordMatrix_append]

private abbrev RawMatrix := Vector (Vector Terms 3) 3

private def lift (x y : Int) (a : RawMatrix) : Matrix Laurent := fun i j => specialize x y a[i.val][j.val]

private def rawMul (a b : RawMatrix) : RawMatrix := Vector.ofFn fun i => Vector.ofFn fun j =>
  AffineLaurent.add (AffineLaurent.add (AffineLaurent.mul a[i.val][0] b[0][j.val])
    (AffineLaurent.mul a[i.val][1] b[1][j.val])) (AffineLaurent.mul a[i.val][2] b[2][j.val])

private theorem lift_mul (x y : Int) (a b : RawMatrix) : lift x y (rawMul a b) = mul (lift x y a) (lift x y b) := by
  funext i j
  simp [lift,rawMul,LaurentCornerMatrix.mul,specialize_add,specialize_mul]

private def rawBridge (second : Bool) : RawMatrix := Vector.ofFn fun i => Vector.ofFn fun j =>
  AffineLaurent.fixed (bridgePolynomial (if second then .negative else .positive) i j)

private theorem lift_bridge (x y : Int) (second : Bool) :
    lift x y (rawBridge second) = bridge (if second then .negative else .positive) := by
  funext i j
  simp [lift,rawBridge,bridgePolynomial_eq]

private def rawReference (last first : Bool) : RawMatrix := Vector.ofFn fun i => Vector.ofFn fun j =>
  AffineLaurent.fixed (referenceBridgePolynomial last first i j)

private theorem lift_reference (x y : Int) (last first : Bool) :
    lift x y (rawReference last first) = referenceBridge last first := by
  funext i j
  simp [lift,rawReference,referenceBridgePolynomial_eq]

private def weight (n : Exponent) (i : Fin 3) : Exponent := n.scale (if i=0 then -1 else if i=2 then 1 else 0)

private def weightRows (n : Exponent) (a : RawMatrix) : RawMatrix := Vector.ofFn fun i => Vector.ofFn fun j =>
  AffineLaurent.shift (weight n i) 1 a[i.val][j.val]

private theorem lift_weightRows (x y : Int) (n : Exponent) (a : RawMatrix) (r : KernelRun)
    (degree : n.degree x y = r.sign.exponent*r.copies) :
    lift x y (weightRows n a) = mul (diagonalPower r.sign r.copies) (lift x y a) := by
  funext i j
  rw [diagonalPower,diagonal_mul]
  simp only [lift,weightRows,Vector.getElem_ofFn,specialize_shift,Ring.intCast_one,Semiring.one_mul,
    weight,degree_scale,degree,direction]
  let w : Int := if i=0 then -1 else if i=2 then 1 else 0
  change monomial (w*(r.sign.exponent*r.copies))*_ = monomial ((r.sign.exponent*w)*r.copies)*_
  rw [Int.mul_comm r.sign.exponent w,Int.mul_assoc]

private def rawCycle (firstSide currentSide : Bool) (n : Exponent) : List Exponent → RawMatrix
  | [] => weightRows n (rawReference currentSide firstSide)
  | j::rest => weightRows n (rawMul (rawBridge currentSide) (rawCycle firstSide (!currentSide) j rest))

private theorem lift_cycle (x y : Int) (firstSide : Bool) (n : Exponent) (ns : List Exponent)
    (r : KernelRun) (rs : List KernelRun) (alt : Alternating r rs)
    (values : (n::ns).map (fun e => e.degree x y) = (r::rs).map (fun r => r.sign.exponent*(r.copies:Int))) :
    lift x y (rawCycle firstSide r.second n ns) = fullCycle firstSide r rs := by
  induction alt generalizing n ns with
  | @last r =>
    cases ns with
    | nil =>
      have eq := List.head_eq_of_cons_eq values
      rw [rawCycle,lift_weightRows x y n _ r eq,lift_reference,fullCycle]
    | cons t ts => simp at values
  | @next r s tail different _ ih =>
    cases ns with
    | nil => simp at values
    | cons t ts =>
      have heads := List.head_eq_of_cons_eq values
      have tails := List.tail_eq_of_cons_eq values
      have side : (!r.second) = s.second := by cases h : r.second <;> cases hs : s.second <;> simp_all
      rw [rawCycle,lift_weightRows x y n _ r heads,lift_mul,lift_bridge,side,
        ih t ts tails,fullCycle]

/-- Cleared Laurent trace for a nonempty alternating word of affine powers. -/
def affineKernelTrace (firstSide : Bool) (n : Exponent) (ns : List Exponent) : Terms :=
  let a := rawCycle firstSide firstSide n ns
  AffineLaurent.add (AffineLaurent.add a[(0 : Fin 3).val][(0 : Fin 3).val]
    a[(1 : Fin 3).val][(1 : Fin 3).val]) a[(2 : Fin 3).val][(2 : Fin 3).val]

/-- Specializing the affine trace recovers the exact trace of the run word,
with one common basis factor for each run. -/
theorem affineKernelTrace_eq (x y : Int) (n : Exponent) (ns : List Exponent)
    (r : KernelRun) (rs : List KernelRun) (alt : Alternating r rs)
    (values : (n::ns).map (fun e => e.degree x y) = (r::rs).map (fun r => r.sign.exponent*(r.copies:Int))) :
    specialize x y (affineKernelTrace r.second n ns) =
      basisFactor^(r::rs).length*trace (wordMatrix (kernelRunsSeed (r::rs))) := by
  have atTrace := congrArg LaurentCornerMatrix.trace (lift_cycle x y r.second n ns r rs alt values)
  rw [fullCycle_trace _ _ alt] at atTrace
  simpa only [affineKernelTrace,specialize_add,LaurentCornerMatrix.trace,lift] using atTrace

end Jones.TL₄.FoldKernelTransfer
