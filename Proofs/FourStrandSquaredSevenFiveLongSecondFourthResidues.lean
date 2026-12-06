import Proofs.FourStrandSquaredSevenFiveLongSeparatedResidues
import Proofs.FourStrandSquaredSevenFiveLongSecondFourthArithmetic

/-! Reject the bounded second-fourth cases by the trace modulo 65537. -/

namespace Jones.TL₄.FoldKernelTransfer

private def positiveDivisors (n : Nat) : List Nat :=
  ((List.range' 1 n.sqrt).filter fun d => n%d == 0).flatMap fun d => [d,n/d]

private theorem positiveDivisors_complete (n d : Nat) (positive : 0 < n) (divides : d ∣ n) :
    d ∈ positiveDivisors n := by
  obtain ⟨q,eq⟩ := divides
  have dPos : 0 < d := by
    cases d with
    | zero => simp [eq] at positive
    | succ d => omega
  have qPos : 0 < q := by
    cases q with
    | zero => simp [eq] at positive
    | succ q => omega
  have push (p : Nat) (pPos : 0 < p) (inside : p ≤ n.sqrt) (dvd : p ∣ n) :
      p ∈ (List.range' 1 n.sqrt).filter (fun j => (n%j) == 0) :=
    List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨pPos,by omega⟩,by simp [Nat.mod_eq_zero_of_dvd dvd]⟩
  by_cases small : d ≤ n.sqrt
  · exact List.mem_flatMap.mpr ⟨d,push d dPos small ⟨q,eq⟩,by simp⟩
  · have qSmall : q ≤ n.sqrt := by
      by_cases qInside : q ≤ n.sqrt
      · exact qInside
      · have tooLarge := Nat.mul_le_mul (by omega : n.sqrt+1 ≤ d) (by omega : n.sqrt+1 ≤ q)
        rw [← eq] at tooLarge
        exact False.elim (Nat.not_lt_of_ge tooLarge (Nat.lt_succ_sqrt n))
    have quotient : n/q = d := by rw [eq,Nat.mul_div_cancel _ qPos]
    exact List.mem_flatMap.mpr ⟨q,push q qPos qSmall ⟨d,by rw [eq,Nat.mul_comm]⟩,by simp [quotient]⟩

private def exceptionalSixth (e z : Int) : List Int :=
  let n := (fiveLongSecondFourthRemainder e z).natAbs
  let k := 5-2*z
  (positiveDivisors n).flatMap fun (d : Nat) =>
    ([(d:Int),-(d:Int)].filter fun l => (l-k)%(2*e) == 0).map fun l => (l-k)/(2*e)

private theorem exceptionalSixth_complete (e f z a : Int) (eCase : e = 1 ∨ e = 2)
    (difference : z = 0 ∨ z = 1)
    (root : fiveLongSeparatedSlope id e f z*a*(a+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0) :
    f ∈ exceptionalSixth e z := by
  let n := (fiveLongSecondFourthRemainder e z).natAbs
  let k := 5-2*z
  let L := 2*e*f+k
  have positive : 0 < n := by rcases eCase with rfl | rfl <;> rcases difference with rfl | rfl <;> decide
  have divides : L.natAbs ∣ n := Int.natAbs_dvd_natAbs.mpr (fiveLongSecondFourth_remainder_dvd e f z a root)
  have divisor := positiveDivisors_complete n L.natAbs positive divides
  have signs : L = (L.natAbs : Int) ∨ L = -(L.natAbs : Int) := Int.natAbs_eq L
  have residue : (L-k)%(2*e) = 0 := by
    have equality : L-k = (2*e)*f := by dsimp only [L]; omega
    rw [equality]
    exact Int.emod_eq_zero_of_dvd ⟨f,rfl⟩
  have recover : (L-k)/(2*e) = f := by
    have equality : L-k = (2*e)*f := by dsimp only [L]; omega
    rw [equality,Int.mul_ediv_cancel_left f (by omega)]
  refine List.mem_flatMap.mpr ⟨L.natAbs,divisor,List.mem_map.mpr
    ⟨L,List.mem_filter.mpr ⟨by simpa using signs,?_⟩,recover⟩⟩
  change (((L-k)%(2*e)) == 0) = true
  simp [residue]

/-- Quadratic roots in the two exceptional rows found by divisibility. -/
def fiveLongQuadraticExceptionalRoots : List (Int × Int × Int × Int) :=
  ([1,2] : List Int).flatMap fun e => ([0,1] : List Int).flatMap fun z =>
    ((exceptionalSixth e z).filter fun f => 3 ≤ f.natAbs).flatMap fun f =>
      (fiveLongQuadraticRoots e f z).map fun a => (e,f,z,a)

theorem fiveLongQuadraticExceptionalRoots_mem (e f z a : Int) (eCase : e = 1 ∨ e = 2)
    (difference : z = 0 ∨ z = 1) (fLong : f ≤ -3 ∨ 3 ≤ f)
    (root : fiveLongSeparatedSlope id e f z*a*(a+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0) :
    (e,f,z,a) ∈ fiveLongQuadraticExceptionalRoots := by
  have eMem : e ∈ ([1,2] : List Int) := by simpa using eCase
  have zMem : z ∈ ([0,1] : List Int) := by simpa using difference
  have fMem := exceptionalSixth_complete e f z a eCase difference root
  have fAbs : 3 ≤ f.natAbs := by
    have signs := Int.natAbs_eq f
    omega
  have aMem := fiveLongQuadraticRoots_complete e a f z
    (fiveLongSecondFourthSlope_ne_zero e f z eCase fLong difference) root
  exact List.mem_flatMap.mpr ⟨e,eMem,List.mem_flatMap.mpr
    ⟨z,zMem,List.mem_flatMap.mpr ⟨f,List.mem_filter.mpr ⟨fMem,by simp [fAbs]⟩,
      List.mem_map.mpr ⟨a,aMem,rfl⟩⟩⟩⟩

/-- Recover the seed orbit with the second and fourth single squares. -/
def fiveLongSecondFourthExponents (s e f z a : Int) (i : Fin 7) : Int :=
  let x := -(e+2)
  let c := -(2*a+(e+2)*f)
  let originalZ := if s=1 then 1-z else z
  let g := originalZ+s*(2-f-x)
  (#v[s*a,s,s*c,s,s*(x-a-c),-s*f,g])[i.val]

/-- The arithmetic candidate has at least three squares at all five remaining positions. -/
def fiveLongSecondFourthLong (w : Fin 7 → Int) : Bool :=
  ([0,2,4,5,6] : List (Fin 7)).all fun i => 3 ≤ (w i).natAbs

private def traceCheck (cases : List (Int × Int × Int × Int)) : Bool :=
  cases.all fun (e,f,z,a) => ([1,-1] : List Int).all fun s =>
    let w := fiveLongSecondFourthExponents s e f z a
    !(fiveLongSecondFourthLong w && sevenSquaredTraceTest65537Table w)

set_option maxHeartbeats 950000 in
set_option maxRecDepth 8192 in
private theorem rectangle_checked : traceCheck fiveLongQuadraticRectangleRoots = true := by decide +kernel

set_option maxHeartbeats 950000 in
set_option maxRecDepth 8192 in
private theorem exception_checked : traceCheck fiveLongQuadraticExceptionalRoots = true := by decide +kernel

/-- Every arithmetic candidate with five longer runs fails the standard trace. -/
theorem fiveLongSecondFourth_trace_rejects_root (s e f z a : Int) (sign : s = 1 ∨ s = -1)
    (difference : z = 0 ∨ z = 1) (fLong : f ≤ -3 ∨ 3 ≤ f)
    (cases : (3 ≤ e ∧ e < 16 ∧ -16 < f ∧ f ≤ -3) ∨ e=1 ∨ e=2)
    (root : fiveLongSeparatedSlope id e f z*a*(a+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0)
    (long : fiveLongSecondFourthLong (fiveLongSecondFourthExponents s e f z a) = true) :
    sevenSquaredTraceTest65537Table (fiveLongSecondFourthExponents s e f z a) = false := by
  have sMem : s ∈ ([1,-1] : List Int) := by simpa using sign
  have runCheck (cases : List (Int × Int × Int × Int)) (checked : traceCheck cases = true)
      (mem : (e,f,z,a) ∈ cases) :
      sevenSquaredTraceTest65537Table (fiveLongSecondFourthExponents s e f z a) = false := by
    have row := List.all_eq_true.mp checked _ mem
    have result := List.all_eq_true.mp row _ sMem
    change (!(fiveLongSecondFourthLong _ && sevenSquaredTraceTest65537Table _)) = true at result
    simpa [long] using result
  rcases cases with rectangle | exceptional
  · exact runCheck _ rectangle_checked (fiveLongQuadraticRectangleRoots_mem e f z a difference rectangle root)
  · exact runCheck _ exception_checked (fiveLongQuadraticExceptionalRoots_mem e f z a exceptional difference fLong root)

end Jones.TL₄.FoldKernelTransfer
