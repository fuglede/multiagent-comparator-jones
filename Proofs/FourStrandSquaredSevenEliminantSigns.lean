import Proofs.IntegerSignPolynomial
import Proofs.FourStrandSquaredSevenSecondEliminant
import Proofs.FourStrandSquaredSixRunArithmetic

/-! Sign certificates for the five-variable seven-run derivative obstruction. -/

namespace Jones.TL₄.FoldKernelTransfer

open IntegerSignPolynomial

/-- Interpret a capped exponent as a signed ray, or as a fixed exponent within the cap. -/
def squaredExponentSignPolynomial (n : Int) (i : Nat) : IntegerSignPolynomial :=
  if n ≤ -3 then const n - var i
  else if 3 ≤ n then const n + var i
  else const n

/-- The nonnegative distance from the cap along an exponent ray. -/
def squaredExponentSignSlack (n : Int) : Int :=
  if n ≤ -3 then -n-3 else if 3 ≤ n then n-3 else 0

theorem squaredExponentSignSlack_nonneg (n : Int) : 0 ≤ squaredExponentSignSlack n := by
  unfold squaredExponentSignSlack
  split
  · omega
  · split <;> omega

theorem squaredExponentSignPolynomial_eval (u : Nat → Int) (n : Int) (i : Nat) (atIndex : u i = squaredExponentSignSlack n) :
    (squaredExponentSignPolynomial (capSquaredExponent 3 n) i).eval u = n := by
  by_cases low : n ≤ -3
  · have clipped : capSquaredExponent 3 n = -3 := by
      change max (-3 : Int) (min n 3) = -3
      rw [Int.min_eq_left (by omega),Int.max_eq_left low]
    simp [squaredExponentSignPolynomial,clipped,atIndex,squaredExponentSignSlack,low] <;> omega
  · by_cases high : 3 ≤ n
    · have clipped : capSquaredExponent 3 n = 3 := by
        change max (-3 : Int) (min n 3) = 3
        rw [Int.min_eq_right high,Int.max_eq_right (by decide)]
      simp [squaredExponentSignPolynomial,clipped,atIndex,squaredExponentSignSlack,low,high] <;> omega
    · have clipped : capSquaredExponent 3 n = n := by
        change max (-3 : Int) (min n 3) = n
        rw [Int.min_eq_left (by omega),Int.max_eq_right (by omega)]
      simp [squaredExponentSignPolynomial,clipped,low,high]

private def eliminant (a b c d f z : Int) : IntegerSignPolynomial :=
  forwardSevenSecondEliminant const (squaredExponentSignPolynomial a 0) (squaredExponentSignPolynomial b 1) (squaredExponentSignPolynomial c 2)
    (squaredExponentSignPolynomial d 3) (squaredExponentSignPolynomial f 4) (const z)

/-- Test whether the eliminated derivative has a fixed nonzero sign on
the five indicated capped signed exponents. -/
def sevenSecondEliminantReject (a b c d f z : Int) : Bool :=
  let p := eliminant a b c d f z
  p.positive || (-p).positive

/-- The five capped exponents used by the sign test and the alternating difference. -/
abbrev SevenSecondEliminantInput := Int × Int × Int × Int × Int × Int

/-- Apply the sign check to a certificate input. -/
def SevenSecondEliminantInput.rejected : SevenSecondEliminantInput → Bool
  | (a,b,c,d,f,z) => sevenSecondEliminantReject a b c d f z

/-- A root of the eliminated derivative cannot be rejected by the
coefficient-sign check on exponents capped at three squares. -/
theorem sevenSecondEliminantReject_eq_false_of_root (a b c d f z : Int)
    (root : forwardSevenSecondEliminant id a b c d f z = 0) :
    sevenSecondEliminantReject (capSquaredExponent 3 a) (capSquaredExponent 3 b)
      (capSquaredExponent 3 c) (capSquaredExponent 3 d) (capSquaredExponent 3 f) z = false := by
  let u : Nat → Int
    | 0 => squaredExponentSignSlack a
    | 1 => squaredExponentSignSlack b
    | 2 => squaredExponentSignSlack c
    | 3 => squaredExponentSignSlack d
    | _ => squaredExponentSignSlack f
  have nonneg (i : Nat) : 0 ≤ u i := by
    unfold u
    split <;> apply squaredExponentSignSlack_nonneg
  let p := eliminant (capSquaredExponent 3 a) (capSquaredExponent 3 b)
    (capSquaredExponent 3 c) (capSquaredExponent 3 d) (capSquaredExponent 3 f) z
  have value : p.eval u = 0 := by
    have coefficients :
        p.eval u = forwardSevenSecondEliminant id
          ((squaredExponentSignPolynomial (capSquaredExponent 3 a) 0).eval u)
          ((squaredExponentSignPolynomial (capSquaredExponent 3 b) 1).eval u)
          ((squaredExponentSignPolynomial (capSquaredExponent 3 c) 2).eval u)
          ((squaredExponentSignPolynomial (capSquaredExponent 3 d) 3).eval u)
          ((squaredExponentSignPolynomial (capSquaredExponent 3 f) 4).eval u) z := by
      simp only [p,eliminant,forwardSevenSecondEliminant,eval_add,eval_sub,eval_mul,eval_const,id_eq]
    rwa [coefficients,squaredExponentSignPolynomial_eval u a 0 rfl,squaredExponentSignPolynomial_eval u b 1 rfl,squaredExponentSignPolynomial_eval u c 2 rfl,
      squaredExponentSignPolynomial_eval u d 3 rfl,squaredExponentSignPolynomial_eval u f 4 rfl]
  apply Bool.eq_false_iff.mpr
  intro reject
  change p.positive || (-p).positive = true at reject
  rcases Bool.or_eq_true_iff.mp reject with up | down
  · exact (Int.ne_of_gt (eval_pos_of_positive u nonneg p up)) value
  · have neg := eval_pos_of_positive u nonneg (-p) down
    simp [value] at neg

/-- A unit-Jones first-to-first seed passes this sign test after capping
the five selected signed exponents at three squares. -/
theorem sevenSecondEliminantReject_eq_false_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let x := a.signedCopies+c.signedCopies+e.signedCopies
    let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
    sevenSecondEliminantReject (capSquaredExponent 3 a.signedCopies) (capSquaredExponent 3 b.signedCopies)
      (capSquaredExponent 3 c.signedCopies) (capSquaredExponent 3 d.signedCopies)
      (capSquaredExponent 3 f.signedCopies) z = false :=
  sevenSecondEliminantReject_eq_false_of_root _ _ _ _ _ _
    (squared_first_seven_run_second_eliminant_zero v a b c d e f g ha hb hc hd he hf hg factor unit)

end Jones.TL₄.FoldKernelTransfer
