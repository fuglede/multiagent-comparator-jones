import Proofs.LaurentAtOne
import Init.Grind

/-!
# Second moments of the five-strand full-twist trace equation
-/

namespace Jones.TL₅

open SparseLaurent Lean.Grind

private def secondMoment (p : Polynomial) : Int := weightedSum p (fun e => e*e)

private theorem secondMoment_shiftedWeight (p : Polynomial) (d : Int) :
    weightedSum p (fun e => (e+d)*(e+d)) =
      secondMoment p+2*d*firstMoment p+d*d*valueAtOne p := by
  induction p with
  | nil => simp [secondMoment, firstMoment, valueAtOne, weightedSum]
  | cons term p ih =>
    obtain ⟨e,a⟩ := term
    change a*((e+d)*(e+d))+weightedSum p (fun e => (e+d)*(e+d)) =
      (a*(e*e)+secondMoment p)+2*d*(a*e+firstMoment p)+d*d*(a*1+valueAtOne p)
    rw [ih]
    grind only

private theorem secondMoment_addShift (p q : Polynomial) (d : Int) :
    secondMoment (addShift p q d 1) =
      secondMoment p+secondMoment q+2*d*firstMoment q+d*d*valueAtOne q := by
  unfold secondMoment
  rw [weightedSum_addShift, Int.one_mul, secondMoment_shiftedWeight]
  unfold secondMoment
  grind only

/-- The three Laurent terms after shifting the two nontrivial block
contributions by the powers of the five-strand full twist. -/
def fullTwistTraceShift (p₀ p₁ p₂ : Polynomial) (m : Int) : Polynomial :=
  addShift (addShift p₀ p₁ (5*m) 1) p₂ (8*m) 1

private theorem moment_equation (p₀ p₁ p₂ : Polynomial) (h m : Int)
    (trace₁ : valueAtOne p₁ = -2) (trace₂ : valueAtOne p₂ = 0)
    (constraint : coefficient (fullTwistTraceShift p₀ p₁ p₂ m) =
      coefficient [(-(h+10*m),1)]) :
    secondMoment p₀+secondMoment p₁+secondMoment p₂+
      m*(10*firstMoment p₁+16*firstMoment p₂)-50*m*m = (h+10*m)*(h+10*m) := by
  have equation := weightedSum_congr constraint (fun e => e*e)
  change secondMoment (fullTwistTraceShift p₀ p₁ p₂ m) =
    secondMoment [(-(h+10*m),1)] at equation
  rw [fullTwistTraceShift, secondMoment_addShift, secondMoment_addShift, trace₁, trace₂] at equation
  have monomial : secondMoment [(-(h+10*m),1)] = (h+10*m)*(h+10*m) := by
    simp only [secondMoment, weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.one_mul, Int.add_zero]
    grind only
  rw [monomial] at equation
  grind only

/-- If two distinct twist counts satisfy the five-strand Laurent equation,
their sum is determined by the two first moments and the base writhe. -/
theorem sum_of_distinct_fullTwist_trace_solutions (p₀ p₁ p₂ : Polynomial) (h m n : Int)
    (trace₁ : valueAtOne p₁ = -2) (trace₂ : valueAtOne p₂ = 0) (distinct : m ≠ n)
    (first : coefficient (fullTwistTraceShift p₀ p₁ p₂ m) =
      coefficient [(-(h+10*m),1)])
    (second : coefficient (fullTwistTraceShift p₀ p₁ p₂ n) =
      coefficient [(-(h+10*n),1)]) :
    150*(m+n) = 10*firstMoment p₁+16*firstMoment p₂-20*h := by
  have hm := moment_equation p₀ p₁ p₂ h m trace₁ trace₂ first
  have hn := moment_equation p₀ p₁ p₂ h n trace₁ trace₂ second
  let c := secondMoment p₀+secondMoment p₁+secondMoment p₂
  let b := 10*firstMoment p₁+16*firstMoment p₂
  change c+m*b-50*m*m = (h+10*m)*(h+10*m) at hm
  change c+n*b-50*n*n = (h+10*n)*(h+10*n) at hn
  change 150*(m+n) = b-20*h
  have factor : (m-n)*(b-20*h-150*(m+n)) = 0 := by
    calc
      _ = ((c+m*b-50*m*m)-(h+10*m)*(h+10*m))-
          ((c+n*b-50*n*n)-(h+10*n)*(h+10*n)) := by grind only
      _ = _ := by rw [hm, hn]; simp
  rcases Int.mul_eq_zero.mp factor with zero | zero <;> omega

/-- The full-twist Laurent equation admits at most two integral twist
counts under the knot trace values at parameter one. -/
theorem fullTwist_trace_solutions_at_most_two (p₀ p₁ p₂ : Polynomial) (h m n k : Int)
    (trace₁ : valueAtOne p₁ = -2) (trace₂ : valueAtOne p₂ = 0)
    (mn : m ≠ n) (mk : m ≠ k) (nk : n ≠ k)
    (first : coefficient (fullTwistTraceShift p₀ p₁ p₂ m) =
      coefficient [(-(h+10*m),1)])
    (second : coefficient (fullTwistTraceShift p₀ p₁ p₂ n) =
      coefficient [(-(h+10*n),1)])
    (third : coefficient (fullTwistTraceShift p₀ p₁ p₂ k) =
      coefficient [(-(h+10*k),1)]) : False := by
  have a := sum_of_distinct_fullTwist_trace_solutions p₀ p₁ p₂ h m n trace₁ trace₂ mn first second
  have b := sum_of_distinct_fullTwist_trace_solutions p₀ p₁ p₂ h m k trace₁ trace₂ mk first third
  omega

end Jones.TL₅
