import Proofs.FourStrandSquaredSevenFiveLongSecondFourthResidues

/-! Quadratic exclusion for opposite single squares in positions one and four. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- When the first and fourth exponents are normalized to one and
minus one, the area-reduced quadratic has variable minus the third exponent. -/
theorem fiveLongFirstFourthOppositeTransform (n e f z : Int) :
    let x := e+2
    let h := x*f
    forwardSevenSecondCore id 1 (1-n-h) (-n) (-1) x f z =
      fiveLongSeparatedSlope id e f z*n*(n+h-1)+fiveLongSeparatedConstant id e f z := by
  simp only [forwardSevenSecondCore,fiveLongSeparatedSlope,fiveLongSeparatedConstant,id_eq]
  grind only

/-- Recover the first-to-first seed after the opposing single squares are normalized. -/
def fiveLongFirstFourthOppositeExponents (s e f z n : Int) (k : Fin 7) : Int :=
  let x := e+2
  let c := -n
  let b := 1+c-x*f
  let originalZ := if s=1 then z else 1-z
  let g := originalZ+s*(b-1+f-x)
  (#v[s,s*b,s*c,-s,s*(x-1-c),s*f,g])[k.val]

private theorem no_small_root (e f z n : Int) (eCase : e = -2 ∨ e = -1 ∨ e = 0)
    (fLong : f ≤ -3 ∨ 3 ≤ f) (difference : z=0 ∨ z=1)
    (signs : 0 < (1-n-(e+2)*f)*(-n))
    (root : fiveLongSeparatedSlope id e f z*n*(n+(e+2)*f-1)+fiveLongSeparatedConstant id e f z=0) :
    False := by
  have special := fiveLongQuadratic_small_roots e f z n eCase fLong difference root
  rcases special with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
  · simp at signs
  · simp at signs
  · simp at signs
  · have zero : 1-(1-f)-((-1)+2)*f = 0 := by simp; omega
    rw [zero,Int.zero_mul] at signs
    omega
  · have eq : (1-(-f)-(0+2)*f)*(-(-f)) = (1-f)*f := by grind only
    rw [eq] at signs
    have opposite : (1-f)*f < 0 := by
      rcases fLong with negative | positive
      · exact Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      · exact Int.mul_neg_of_neg_of_pos (by omega) (by omega)
    omega
  · have eq : (1-(1-f)-(0+2)*f)*(-(1-f)) = (-f)*(f-1) := by grind only
    rw [eq] at signs
    have opposite : (-f)*(f-1) < 0 := by
      rcases fLong with negative | positive
      · exact Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      · exact Int.mul_neg_of_neg_of_pos (by omega) (by omega)
    omega

private def oppositeTraceCheck (cases : List (Int × Int × Int × Int)) : Bool :=
  cases.all fun (e,f,z,n) => ([1,-1] : List Int).all fun s =>
    !sevenSquaredTraceTest65537Table (fiveLongFirstFourthOppositeExponents s e f z n)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
private theorem rectangle_checked : oppositeTraceCheck fiveLongQuadraticRectangleRoots = true := by
  decide +kernel

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
private theorem exceptional_checked : oppositeTraceCheck fiveLongQuadraticExceptionalRoots = true := by
  decide +kernel

/-- Every arithmetic possibility for the opposite-sign pair fails the modular trace. -/
theorem fiveLongFirstFourthOpposite_trace_rejects_root (s e f z n : Int)
    (short : s=1 ∨ s= -1) (difference : z=0 ∨ z=1)
    (fLong : f ≤ -3 ∨ 3 ≤ f) (signs : 0 < (1-n-(e+2)*f)*(-n))
    (root : fiveLongSeparatedSlope id e f z*n*(n+(e+2)*f-1)+fiveLongSeparatedConstant id e f z=0) :
    sevenSquaredTraceTest65537Table (fiveLongFirstFourthOppositeExponents s e f z n) = false := by
  have sMem : s ∈ ([1,-1] : List Int) := by simpa using short
  have reject (cases : List (Int × Int × Int × Int)) (checked : oppositeTraceCheck cases = true)
      (mem : (e,f,z,n) ∈ cases) :
      sevenSquaredTraceTest65537Table (fiveLongFirstFourthOppositeExponents s e f z n) = false := by
    have row := List.all_eq_true.mp checked _ mem
    have hit := List.all_eq_true.mp row _ sMem
    simpa only [Bool.not_eq_true'] using hit
  by_cases eLong : e ≤ -3 ∨ 3 ≤ e
  · have rectangle := fiveLongSeparated_root_bounded e n f z eLong fLong difference root
    exact reject _ rectangle_checked (fiveLongQuadraticRectangleRoots_mem e f z n difference rectangle root)
  · by_cases exceptional : e=1 ∨ e=2
    · exact reject _ exceptional_checked (fiveLongQuadraticExceptionalRoots_mem e f z n exceptional difference fLong root)
    · exact False.elim (no_small_root e f z n (by omega) fLong difference signs root)

end Jones.TL₄.FoldKernelTransfer
