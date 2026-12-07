import Proofs.FourStrandSquaredSevenFiveLong
import Proofs.FourStrandSquaredSevenEliminantSigns

/-! Exact area elimination when the first and sixth runs are single squares. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind IntegerSignPolynomial

private def coreX [Add K] [Sub K] [Mul K] (k : Int → K) (b c d z : K) : K :=
  let q := k 1+c
  let L := k 9+k 6*z
  let J := k 6+k 12*z
  k 12*b*b+(k 12*(q+k 1)*d+J)*b+k 4*q*(q+k 1)*d*d+L*q*d+q*(L-k 4*(q+k 1))

private def coreB [Add K] [Sub K] [Mul K] (k : Int → K) (c d x z : K) : K :=
  let q := k 1+c
  let L := k 9+k 6*z
  let J := k 6+k 12*z
  k 12*x*x+k 12*c*d*x+k 4*q*(q-k 2)*d*d-J*x+(k 3-k 6*z)*q*d+q*(L-k 4*(q+k 1))

private theorem factorXOne (b c d z : Int) :
    forwardSevenSecondCore id 1 b c d (-(b+(1+c)*d)) 1 z =
      c*d*coreX id b c d z := by
  simp only [forwardSevenSecondCore,coreX,id_eq]
  grind only

private theorem factorBOne (c d x z : Int) :
    forwardSevenSecondCore id 1 (-((1+c)*d+x)) c d x 1 z =
      c*d*coreB id c d x z := by
  simp only [forwardSevenSecondCore,coreB,id_eq]
  grind only

/-- A global change of exponent signs complements the alternating difference. -/
theorem forwardSevenSecondCore_negate (a b c d x f z : Int) :
    forwardSevenSecondCore id (-a) (-b) (-c) (-d) (-x) (-f) (1-z) =
      forwardSevenSecondCore id a b c d x f z := by
  simp only [forwardSevenSecondCore,id_eq]
  grind only

private def normalizedDifference (s z : Int) : Int := if s = 1 then z else 1-z

private def fixedNonzero (p : IntegerSignPolynomial) : Bool :=
  p.positive || (-p).positive

/-- Try both area substitutions after removing the nonzero factors of the
quartic. The signed caps with opposite single squares pass this check. -/
def sevenFiveLongEndPrefixReject (z : Int) : List Int → Bool
  | [a,b,c,d,e,f,_] =>
    if a = f then
      let expand := fun n i => const a * squaredExponentSignPolynomial n i
      let B := expand b 0
      let C := expand c 1
      let D := expand d 2
      let X := const 1+C+expand e 3
      let Z := const (normalizedDifference a z)
      fixedNonzero (coreB const C D X Z) || fixedNonzero (coreX const B C D Z)
    else false
  | _ => false

private theorem fixedNonzero_eq_false (u : Nat → Int) (nonneg : ∀ i, 0 ≤ u i)
    (p : IntegerSignPolynomial) (zero : p.eval u = 0) : fixedNonzero p = false := by
  apply Bool.eq_false_iff.mpr
  intro reject
  rcases Bool.or_eq_true_iff.mp reject with up | down
  · have sign := eval_pos_of_positive u nonneg p up
    simp [zero] at sign
  · have sign := eval_pos_of_positive u nonneg (-p) down
    simp [zero] at sign

private theorem factoredRoots (s b c d e z : Int) (short : s = 1 ∨ s = -1)
    (cNonzero : c ≠ 0) (dNonzero : d ≠ 0)
    (area : s*b+(s+c)*d+(s+c+e)*s = 0)
    (core : forwardSevenSecondCore id s b c d (s+c+e) s z = 0) :
    coreB id (s*c) (s*d) (1+s*c+s*e) (normalizedDifference s z) = 0 ∧
      coreX id (s*b) (s*c) (s*d) (normalizedDifference s z) = 0 := by
  let B := s*b
  let C := s*c
  let D := s*d
  let X := 1+C+s*e
  let Z := normalizedDifference s z
  have square : s*s = 1 := by rcases short with rfl | rfl <;> decide
  have xEq : X = s*(s+c+e) := by
    change 1+s*c+s*e = s*(s+c+e)
    rw [Int.mul_add,Int.mul_add,square]
  have normalizedArea : B+(1+C)*D+X = 0 := by
    have same : B+(1+C)*D+X = s*b+(s+c)*d+(s+c+e)*s := by
      rw [xEq]
      dsimp [B,C,D]
      grind only
    exact same.trans area
  have normalizedCore : forwardSevenSecondCore id 1 B C D X 1 Z = 0 := by
    rw [xEq]
    rcases short with rfl | rfl
    · simpa [B,C,D,Z,normalizedDifference] using core
    · have flipped := (forwardSevenSecondCore_negate (-1) b c d (-1+c+e) (-1) z).trans core
      simpa [B,C,D,Z,normalizedDifference] using flipped
  have bValue : B = -((1+C)*D+X) := by omega
  have xValue : X = -(B+(1+C)*D) := by omega
  have sNonzero : s ≠ 0 := by omega
  have cdNonzero : C*D ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero sNonzero cNonzero) (Int.mul_ne_zero sNonzero dNonzero)
  have rootB := normalizedCore
  have rootX := normalizedCore
  rw [bValue,factorBOne] at rootB
  rw [xValue,factorXOne] at rootX
  exact ⟨(Int.mul_eq_zero.mp rootB).resolve_left cdNonzero,
    (Int.mul_eq_zero.mp rootX).resolve_left cdNonzero⟩

/-- When both single squares have the same sign, the exact area constraint
and the second derivative force roots of both factored polynomials. -/
theorem sevenFiveLongEndPrefixReject_eq_false_of_area_and_core
    (a b c d e f g z : Int) (shortA : a = 1 ∨ a = -1) (shortF : f = 1 ∨ f = -1)
    (cNonzero : c ≠ 0) (dNonzero : d ≠ 0)
    (area : a*b+(a+c)*d+(a+c+e)*f = 0)
    (core : forwardSevenSecondCore id a b c d (a+c+e) f z = 0) :
    sevenFiveLongEndPrefixReject z ([a,b,c,d,e,f,g].map (capSquaredExponent 3)) = false := by
  have aCap : capSquaredExponent 3 a = a := by rcases shortA with rfl | rfl <;> decide
  have fCap : capSquaredExponent 3 f = f := by rcases shortF with rfl | rfl <;> decide
  simp only [List.map_cons,List.map_nil,aCap,fCap,sevenFiveLongEndPrefixReject]
  by_cases same : a = f
  · subst f
    simp only
    obtain ⟨rootB,rootX⟩ := factoredRoots a b c d e z shortA cNonzero dNonzero area core
    let u : Nat → Int
      | 0 => squaredExponentSignSlack b
      | 1 => squaredExponentSignSlack c
      | 2 => squaredExponentSignSlack d
      | _ => squaredExponentSignSlack e
    have nonneg (i : Nat) : 0 ≤ u i := by
      unfold u
      split <;> apply squaredExponentSignSlack_nonneg
    let expand := fun n i => const a * squaredExponentSignPolynomial (capSquaredExponent 3 n) i
    let B := expand b 0
    let C := expand c 1
    let D := expand d 2
    let X := const 1+C+expand e 3
    let Z := const (normalizedDifference a z)
    have expandEval (n : Int) (i : Nat) (atIndex : u i = squaredExponentSignSlack n) :
        (expand n i).eval u = a*n := by
      simp only [expand,eval_mul,eval_const,squaredExponentSignPolynomial_eval u n i atIndex]
    have bEval : B.eval u = a*b := expandEval b 0 rfl
    have cEval : C.eval u = a*c := expandEval c 1 rfl
    have dEval : D.eval u = a*d := expandEval d 2 rfl
    have xEval : X.eval u = 1+a*c+a*e := by simp only [X,eval_add,eval_const,cEval,expandEval e 3 rfl]
    have reducedB : (coreB const C D X Z).eval u = 0 := by
      simp only [coreB,eval_add,eval_sub,eval_mul,eval_const,cEval,dEval,xEval,Z]
      exact rootB
    have reducedX : (coreX const B C D Z).eval u = 0 := by
      simp only [coreX,eval_add,eval_sub,eval_mul,eval_const,bEval,cEval,dEval,Z]
      exact rootX
    change (fixedNonzero (coreB const C D X Z) || fixedNonzero (coreX const B C D Z)) = false
    rw [fixedNonzero_eq_false u nonneg _ reducedB,fixedNonzero_eq_false u nonneg _ reducedX]
    rfl
  · rw [ite_eq_right same]

end Jones.TL₄.FoldKernelTransfer
