import Proofs.FourStrandSquaredSevenFiveLongSeparatedQuadratic

/-! Quadratic arithmetic for single squares in the second and fourth positions. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- After area elimination, the second-fourth case uses the same
quadratic as the first-third case with changed variables. -/
theorem fiveLongSecondFourthTransform (a e f z : Int) :
    let x := -(e+2)
    let h := (e+2)*f
    forwardSevenSecondCore id a 1 (-(2*a+h)) 1 x (-f) (1-z) =
      fiveLongSeparatedSlope id e f z*a*(a+h-1)+fiveLongSeparatedConstant id e f z := by
  simp only [forwardSevenSecondCore,fiveLongSeparatedSlope,fiveLongSeparatedConstant,id_eq]
  grind only

/-- The nonzero remainder that bounds the exceptional sixth exponents. -/
def fiveLongSecondFourthRemainder (e z : Int) : Int :=
  let k := 5-2*z
  (e+2)*(e+1)*k*(k+2*e)*(k+4*e)

private theorem exceptional_remainder (e f k : Int) :
    (2*e)*(2*e)*((e+2)*f*(f-1)*(e+1)*(4*e*f+4*e+3*k)) -
      (e+2)*(e+1)*k*(k+2*e)*(k+4*e) =
       (2*e*f+k)*((e+2)*(e+1)*
         ((2*e*f)*(2*e*f)*2+k*(2*e*f)-k*(k+6*e)-8*e*e)) := by
  grind only

/-- At the two exceptional fifth-exponent parameters, the leading
coefficient supplies a divisor of a known nonzero integer. -/
theorem fiveLongSecondFourth_remainder_dvd (e f z a : Int)
    (root : fiveLongSeparatedSlope id e f z*a*(a+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0) :
    2*e*f+(5-2*z) ∣ fiveLongSecondFourthRemainder e z := by
  let k := 5-2*z
  let L := 2*e*f+k
  let C := fiveLongSeparatedConstant id e f z
  have leading : fiveLongSeparatedSlope id e f z = 6*L := by
    simp only [fiveLongSeparatedSlope,L,k,id_eq]
    grind only
  have divides : L ∣ C := by
    rw [leading] at root
    exact ⟨-6*a*(a+(e+2)*f-1),by grind only⟩
  have expansion : (2*e)*(2*e)*C-fiveLongSecondFourthRemainder e z =
      L*((e+2)*(e+1)*((2*e*f)*(2*e*f)*2+k*(2*e*f)-k*(k+6*e)-8*e*e)) := by
    have constant : C = (e+2)*f*(f-1)*(e+1)*(4*e*f+4*e+3*k) := by
      simp only [C,fiveLongSeparatedConstant,id_eq,k]
      grind only
    rw [constant]
    exact exceptional_remainder e f k
  obtain ⟨q,Ceq⟩ := divides
  refine ⟨(2*e)*(2*e)*q-((e+2)*(e+1)*((2*e*f)*(2*e*f)*2+k*(2*e*f)-k*(k+6*e)-8*e*e)),?_⟩
  rw [Ceq] at expansion
  have rearrange (p l q r m : Int) (eq : p*(l*q)-r = l*m) : r = l*(p*q-m) := by
    calc
      r = p*(l*q)-l*m := by omega
      _ = l*(p*q-m) := by grind only
  exact rearrange _ _ _ _ _ expansion

/-- The leading coefficient of each exceptional quadratic is nonzero. -/
theorem fiveLongSecondFourthSlope_ne_zero (e f z : Int) (eCase : e = 1 ∨ e = 2)
    (fLong : f ≤ -3 ∨ 3 ≤ f) (difference : z = 0 ∨ z = 1) :
    fiveLongSeparatedSlope id e f z ≠ 0 := by
  rcases eCase with rfl | rfl <;> rcases fLong with _ | _ <;> rcases difference with rfl | rfl <;>
    simp only [fiveLongSeparatedSlope,id_eq] <;> omega

/-- The three degenerate quadratic rows have explicit integer roots. -/
theorem fiveLongQuadratic_small_roots (e f z a : Int) (casesE : e = -2 ∨ e = -1 ∨ e = 0)
    (_fLong : f ≤ -3 ∨ 3 ≤ f) (_difference : z = 0 ∨ z = 1)
    (root : fiveLongSeparatedSlope id e f z*a*(a+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0) :
    (e = -2 ∧ (a = 0 ∨ a = 1)) ∨ (e = -1 ∧ (a = 0 ∨ a = 1-f)) ∨
      (e = 0 ∧ (a = -f ∨ a = 1-f)) := by
  rcases casesE with rfl | rfl | rfl
  · have eq : (-24*f+30-12*z)*a*(a-1) = 0 := by
      simpa [fiveLongSeparatedSlope,fiveLongSeparatedConstant] using root
    have nonzero : -24*f+30-12*z ≠ 0 := by omega
    rw [Int.mul_assoc] at eq
    have roots := Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp eq).resolve_left nonzero)
    exact Or.inl ⟨rfl,by omega⟩
  · have eq : (-12*f+30-12*z)*a*(a+f-1) = 0 := by
      simpa [fiveLongSeparatedSlope,fiveLongSeparatedConstant] using root
    have nonzero : -12*f+30-12*z ≠ 0 := by omega
    rw [Int.mul_assoc] at eq
    have roots := Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp eq).resolve_left nonzero)
    exact Or.inr (Or.inl ⟨rfl,by omega⟩)
  · have eq : (30-12*z)*((a+f)*(a+f-1)) = 0 := by
      calc
        _ = fiveLongSeparatedSlope id 0 f z*a*(a+(0+2)*f-1)+fiveLongSeparatedConstant id 0 f z := by
          simp only [fiveLongSeparatedSlope,fiveLongSeparatedConstant,id_eq]
          grind only
        _ = 0 := root
    have roots := Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp eq).resolve_left (by omega))
    exact Or.inr (Or.inr ⟨rfl,by omega⟩)

/-- A root is either in the common discriminant rectangle or in one of
the two exceptional rows where the divisor test bounds the sixth exponent. -/
theorem fiveLongSecondFourth_root_cases (e f z a : Int)
    (fLong : f ≤ -3 ∨ 3 ≤ f) (difference : z = 0 ∨ z = 1)
    (aLong : a ≤ -3 ∨ 3 ≤ a)
    (cLong : -(2*a+(e+2)*f) ≤ -3 ∨ 3 ≤ -(2*a+(e+2)*f))
    (fifthLong : -(e+2)+a+(e+2)*f ≤ -3 ∨ 3 ≤ -(e+2)+a+(e+2)*f)
    (root : fiveLongSeparatedSlope id e f z*a*(a+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0) :
    (3 ≤ e ∧ e < 16 ∧ -16 < f ∧ f ≤ -3) ∨ e = 1 ∨ e = 2 := by
  by_cases eLong : e ≤ -3 ∨ 3 ≤ e
  · exact Or.inl (fiveLongSeparated_root_bounded e a f z eLong fLong difference root)
  · by_cases exceptional : e = 1 ∨ e = 2
    · exact Or.inr exceptional
    · have small := fiveLongQuadratic_small_roots e f z a (by omega) fLong difference root
      rcases small with ⟨rfl,zero | one⟩ | ⟨rfl,zero | one⟩ | ⟨rfl,zero | one⟩
      all_goals simp only [Int.reduceNeg,Int.reduceAdd,Int.zero_add,Int.one_mul] at cLong fifthLong
      all_goals omega

end Jones.TL₄.FoldKernelTransfer
