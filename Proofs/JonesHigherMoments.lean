import Proofs.JonesSecondMoment
import Proofs.LaurentMomentsFour

/-! Third and fourth Jones moment identities from the crossing skein relation. -/

namespace Jones

open CoxeterBraid ExactEvaluator SparseLaurent

def jonesMomentsAtOne (b : Braid) : MomentsAtOne := MomentsAtOne.ofPolynomial (referencePolynomial b)

abbrev jonesThirdMoment (b : Braid) : Int := (jonesMomentsAtOne b).third

abbrev jonesFourthMoment (b : Braid) : Int := (jonesMomentsAtOne b).fourth

@[simp] theorem jonesMomentsAtOne_zeroth (b : Braid) : (jonesMomentsAtOne b).zeroth = jonesAtOne b := rfl

@[simp] theorem jonesMomentsAtOne_first (b : Braid) : (jonesMomentsAtOne b).first = jonesFirstMoment b := rfl

@[simp] theorem jonesMomentsAtOne_second (b : Braid) : (jonesMomentsAtOne b).second = jonesSecondMoment b := by
  change weightedSum (referencePolynomial b) (fun e => e^2) = weightedSum (referencePolynomial b) (fun e => e*e)
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- Apply the crossing skein relation to the five moments, retaining the
Laurent monomial shifts on the positive, negative, and smoothed braids. -/
theorem jonesMomentsAtOne_skein (front back : BraidWord n) (i : Fin n) :
    let p := jonesMomentsAtOne ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
    let m := jonesMomentsAtOne ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
    let z := jonesMomentsAtOne ⟨n,front ++ back⟩
    (p.shift 4).add ((m.shift (-4)).scale (-1)) = (z.shift (-2)).add ((z.shift 2).scale (-1)) := by
  dsimp only
  let p := referencePolynomial ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
  let m := referencePolynomial ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
  let z := referencePolynomial ⟨n,front ++ back⟩
  let left := addShift (addShift [] p 4 1) m (-4) (-1)
  let right := addShift (addShift [] z (-2) 1) z 2 (-1)
  have coefficients : coefficient left = coefficient right := by
    funext e
    simp only [left,right,coefficient_addShift,p,m,z,referencePolynomial_correct,
      show ∀ k, coefficient [] k = 0 from fun _ => rfl,
      Int.zero_add,Int.one_mul,Int.neg_mul,Int.sub_eq_add_neg,Int.neg_neg]
    simpa only [Int.sub_eq_add_neg] using jonesCoefficient_skein front back i e
  have moments := MomentsAtOne.ofPolynomial_congr coefficients
  simpa only [left, right, MomentsAtOne.ofPolynomial_addShift, MomentsAtOne.ofPolynomial_nil,
    MomentsAtOne.zero_add, MomentsAtOne.scale_one, p,m,z,jonesMomentsAtOne] using moments

theorem jonesThirdMoment_skein_of_knot (front back : BraidWord n) (i : Fin n)
    (knot : IsKnot ⟨n,front ++ ⟨i,.positive⟩ :: back⟩) :
    let p : Braid := ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
    let m : Braid := ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
    let z : Braid := ⟨n,front ++ back⟩
    jonesThirdMoment p - jonesThirdMoment m =
      -12 * (jonesSecondMoment p + jonesSecondMoment m + jonesSecondMoment z) - 96 := by
  dsimp only
  have switched : IsKnot ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ := by
    simpa only [IsKnot, List.map_append, List.map_cons] using knot
  have smoothed : jonesAtOne ⟨n,front ++ back⟩ = -2 := by
    rw [jonesAtOne_eq_components, closureCount_delete_crossing front back ⟨i,.positive⟩ knot]
    decide
  have cubic := congrArg MomentsAtOne.third (jonesMomentsAtOne_skein front back i)
  simp only [MomentsAtOne.add, MomentsAtOne.scale, MomentsAtOne.shift,
    jonesMomentsAtOne_zeroth, jonesMomentsAtOne_first, jonesMomentsAtOne_second,
    jonesAtOne_of_isKnot knot, jonesAtOne_of_isKnot switched, smoothed,
    jonesFirstMoment_of_isKnot knot, jonesFirstMoment_of_isKnot switched,
    Int.pow_succ, Int.pow_zero, Int.reduceMul] at cubic
  simp only [jonesThirdMoment]
  omega

theorem jonesFourthMoment_skein_of_knot (front back : BraidWord n) (i : Fin n)
    (knot : IsKnot ⟨n,front ++ ⟨i,.positive⟩ :: back⟩) :
    let p : Braid := ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
    let m : Braid := ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
    let z : Braid := ⟨n,front ++ back⟩
    jonesFourthMoment p - jonesFourthMoment m =
      -16 * (jonesThirdMoment p + jonesThirdMoment m + jonesThirdMoment z) + 704 * jonesFirstMoment z := by
  dsimp only
  have switched : IsKnot ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ := by
    simpa only [IsKnot, List.map_append, List.map_cons] using knot
  have quadratic := jonesSecondMoment_skein front back i
  dsimp only at quadratic
  rw [jonesFirstMoment_of_isKnot knot, jonesFirstMoment_of_isKnot switched] at quadratic
  have quartic := congrArg MomentsAtOne.fourth (jonesMomentsAtOne_skein front back i)
  simp only [MomentsAtOne.add, MomentsAtOne.scale, MomentsAtOne.shift,
    jonesMomentsAtOne_zeroth, jonesMomentsAtOne_first, jonesMomentsAtOne_second,
    jonesAtOne_of_isKnot knot, jonesAtOne_of_isKnot switched,
    jonesFirstMoment_of_isKnot knot, jonesFirstMoment_of_isKnot switched,
    Int.pow_succ, Int.pow_zero, Int.reduceMul] at quartic
  simp only [jonesThirdMoment, jonesFourthMoment]
  omega

end Jones
