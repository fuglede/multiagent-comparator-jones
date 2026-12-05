import Proofs.LaurentAtOne

/-! Specializations of the shared Laurent value and first moment. -/

namespace Jones.SparseLaurent

/-- Sum of the coefficients, which evaluates the Laurent polynomial at one. -/
abbrev atOne := valueAtOne

theorem atOne_congr {p q : Polynomial} (h : coefficient p = coefficient q) :
    atOne p = atOne q := weightedSum_congr h (fun _ => 1)

theorem firstMoment_congr {p q : Polynomial} (h : coefficient p = coefficient q) :
    firstMoment p = firstMoment q := weightedSum_congr h id

@[simp] theorem atOne_nil : atOne [] = 0 := rfl

@[simp] theorem atOne_single (e a : Int) : atOne [(e,a)] = a := by
  simp [valueAtOne, weightedSum]

@[simp] theorem firstMoment_single (e a : Int) : firstMoment [(e,a)] = e*a := by
  simp [firstMoment, weightedSum, Int.mul_comm]

theorem atOne_addShift (p q : Polynomial) (shift scale : Int) :
    atOne (addShift p q shift scale) = atOne p + scale * atOne q :=
  valueAtOne_addShift p q shift scale

theorem atOne_timesLoop (p : Polynomial) : atOne (timesLoop p) = -2 * atOne p := by
  simp only [timesLoop, atOne_addShift, atOne_nil, Int.zero_add, Int.neg_mul, Int.one_mul]
  omega

theorem firstMoment_timesLoop (p : Polynomial) : firstMoment (timesLoop p) = -2 * firstMoment p := by
  simp only [timesLoop, firstMoment_addShift, firstMoment_nil, Int.zero_add, Int.neg_mul, Int.one_mul]
  omega

end Jones.SparseLaurent
