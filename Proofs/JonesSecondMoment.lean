import Proofs.JonesMomentDeletion

/-! Crossing-switch formulas for the second Jones moment. -/

namespace Jones.SparseLaurent

/-- Sum the coefficients weighted by the square of the Laurent exponent. -/
def secondMoment (p : Polynomial) : Int := weightedSum p (fun e => e*e)

theorem secondMoment_addShift (p q : Polynomial) (d a : Int) :
    secondMoment (addShift p q d a) =
      secondMoment p + a * (secondMoment q + 2*d*firstMoment q + d*d*valueAtOne q) := by
  have shift : weightedSum q (fun k => (k+d)*(k+d)) =
      secondMoment q + 2*d*firstMoment q + d*d*valueAtOne q := by
    induction q with
    | nil => simp [weightedSum, secondMoment, firstMoment, valueAtOne]
    | cons term q ih =>
      obtain ⟨k,b⟩ := term
      change b*((k+d)*(k+d)) + weightedSum q (fun k => (k+d)*(k+d)) =
        b*(k*k) + secondMoment q + 2*d*(b*k + firstMoment q) + d*d*(b*1 + valueAtOne q)
      rw [ih]
      grind
  unfold secondMoment
  rw [weightedSum_addShift, shift]
  rfl

end Jones.SparseLaurent

namespace Jones

open CoxeterBraid ExactEvaluator SparseLaurent

def jonesSecondMoment (b : Braid) : Int := secondMoment (referencePolynomial b)

theorem jonesSecondMoment_congr {b c : Braid} (same : jonesCoefficient b = jonesCoefficient c) :
    jonesSecondMoment b = jonesSecondMoment c := by
  have coefficients : coefficient (referencePolynomial b) = coefficient (referencePolynomial c) := by
    funext e
    simp only [referencePolynomial_correct, same]
  exact weightedSum_congr coefficients (fun e => e*e)

theorem jonesSecondMoment_of_unit {b : Braid} (unit : jonesCoefficient b = oneCoefficient) :
    jonesSecondMoment b = 0 := by
  have coefficients : coefficient (referencePolynomial b) = coefficient [(0,1)] := by
    funext e
    rw [referencePolynomial_correct, unit]
    simp [coefficient, oneCoefficient]
  exact weightedSum_congr coefficients (fun e => e*e)

theorem jonesSecondMoment_skein (front back : BraidWord n) (i : Fin n) :
    let p : Braid := ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
    let m : Braid := ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
    let z : Braid := ⟨n,front ++ back⟩
    jonesSecondMoment p - jonesSecondMoment m =
      -8 * (jonesFirstMoment p + jonesFirstMoment m + jonesFirstMoment z) := by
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
  have value : valueAtOne p = valueAtOne m := (jonesMoments_skein front back i).1
  have moment : secondMoment left = secondMoment right := weightedSum_congr coefficients (fun e => e*e)
  simp only [left,right,secondMoment_addShift,show secondMoment [] = 0 from rfl,Int.zero_add,
    Int.one_mul,Int.neg_mul,Int.reduceMul] at moment
  change secondMoment p - secondMoment m = -8 * (firstMoment p + firstMoment m + firstMoment z)
  omega

/-- A negative-to-positive switch of a knot changes its second moment by
minus eight times the first moment of the oriented smoothing. -/
theorem jonesSecondMoment_change_sign (front back : BraidWord n) (i : Fin n) (s t : Sign)
    (knot : IsKnot ⟨n,front ++ ⟨i,s⟩ :: back⟩) :
    jonesSecondMoment ⟨n,front ++ ⟨i,s⟩ :: back⟩ - jonesSecondMoment ⟨n,front ++ ⟨i,t⟩ :: back⟩ =
      -4 * (s.exponent - t.exponent) * firstMomentByDeletion (front ++ back) := by
  have positive : IsKnot ⟨n,front ++ ⟨i,.positive⟩ :: back⟩ := by
    simpa only [IsKnot, List.map_append, List.map_cons] using knot
  have negative : IsKnot ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ := by
    simpa only [IsKnot, List.map_append, List.map_cons] using knot
  have switch := jonesSecondMoment_skein front back i
  dsimp only at switch
  rw [jonesFirstMoment_of_isKnot positive, jonesFirstMoment_of_isKnot negative,
    jonesFirstMoment_eq_byDeletion] at switch
  cases s <;> cases t <;> simp only [Sign.exponent] <;> omega

/-- Switching two crossings has mixed second difference `-96` exactly
when deleting both crossings leaves a knot. It is zero otherwise. -/
theorem jonesSecondMoment_mixed_switch (front middle back : BraidWord n) (i j : Fin n)
    (knot : IsKnot ⟨n,front ++ ⟨i,.positive⟩ :: (middle ++ ⟨j,.positive⟩ :: back)⟩) :
    let b (s t : Sign) : Braid := ⟨n,front ++ ⟨i,s⟩ :: (middle ++ ⟨j,t⟩ :: back)⟩
    jonesSecondMoment (b .positive .positive) - jonesSecondMoment (b .negative .positive) -
        (jonesSecondMoment (b .positive .negative) - jonesSecondMoment (b .negative .negative)) =
      if closureCount ((front ++ middle ++ back).map Crossing.index) = 1 then -96 else 0 := by
  dsimp only
  have knot' : IsKnot ⟨n,front ++ ⟨i,.positive⟩ :: (middle ++ ⟨j,.negative⟩ :: back)⟩ := by
    simpa only [IsKnot, List.map_append, List.map_cons] using knot
  rw [jonesSecondMoment_change_sign _ _ _ _ _ knot, jonesSecondMoment_change_sign _ _ _ _ _ knot']
  simp only [Sign.exponent, ← jonesFirstMoment_eq_byDeletion]
  have smoothed := (jonesMoments_skein (front ++ middle) back j).2
  simp only [List.append_assoc] at smoothed
  have two := closureCount_delete_crossing front (middle ++ ⟨j,.positive⟩ :: back) ⟨i,.positive⟩ knot
  have smoothValue : jonesAtOne ⟨n,front ++ (middle ++ ⟨j,.positive⟩ :: back)⟩ = -2 := by
    rw [jonesAtOne_eq_components, two]
    decide
  rw [smoothValue, jonesAtOne_eq_components] at smoothed
  simp only [List.append_assoc] at smoothed ⊢
  have counts : closureCount ((front ++ middle ++ back).map Crossing.index) = 1 ∨
      closureCount ((front ++ middle ++ back).map Crossing.index) = 3 := by
    have changes := ClosurePermutation.cycleCount_insert_changes_one
      ((front ++ middle).map Crossing.index) (back.map Crossing.index) j
    simp only [← closureCount_eq_cycleCount] at changes
    simp only [List.map_append, List.map_cons] at two
    simp only [List.map_append, List.append_assoc] at changes ⊢
    rw [two] at changes
    omega
  rcases counts with count | count <;> simp only [List.append_assoc] at count
  · rw [count] at smoothed ⊢
    rw [show (-2 : Int) ^ (1-1 : Nat) = 1 from rfl] at smoothed
    simp only [ite_true, Int.reduceSub, Int.reduceMul] at smoothed ⊢
    omega
  · rw [count] at smoothed ⊢
    rw [show (-2 : Int) ^ (3-1 : Nat) = 4 from rfl] at smoothed
    simp only [show (3 : Nat) ≠ 1 by decide, ite_false, Int.reduceSub, Int.reduceMul] at smoothed ⊢
    omega

/-- A pair whose double smoothing is a knot precludes unit Jones at all four signings. -/
theorem not_all_unit_of_double_smoothing_knot (front middle back : BraidWord n) (i j : Fin n)
    (knot : IsKnot ⟨n,front ++ ⟨i,.positive⟩ :: (middle ++ ⟨j,.positive⟩ :: back)⟩)
    (smoothed : IsKnot ⟨n,front ++ middle ++ back⟩) :
    ¬ (∀ s t, jonesCoefficient ⟨n,front ++ ⟨i,s⟩ :: (middle ++ ⟨j,t⟩ :: back)⟩ = oneCoefficient) := by
  intro unit
  have mixed := jonesSecondMoment_mixed_switch front middle back i j knot
  dsimp only at mixed
  rw [(isKnot_iff_closureCount _).mp smoothed,
    jonesSecondMoment_of_unit (unit .positive .positive),
    jonesSecondMoment_of_unit (unit .negative .positive),
    jonesSecondMoment_of_unit (unit .positive .negative),
    jonesSecondMoment_of_unit (unit .negative .negative)] at mixed
  exact (by decide : (0 : Int) ≠ -96) mixed

private def signingDifference (front : BraidWord n) : BraidWord n → BraidWord n → Int
  | c :: u, d :: v =>
    let change := if c.sign = d.sign then 0 else
      -4 * (c.sign.exponent - d.sign.exponent) * firstMomentByDeletion (front ++ u)
    change + signingDifference (front ++ [d]) u v
  | _, _ => 0

/-- Compute the second Jones moment difference between two signings of a common knot order. -/
def secondMomentDifference (u v : BraidWord n) : Int := signingDifference [] u v

private theorem secondMoment_eq_signingDifference (front u v : BraidWord n)
    (same : u.map Crossing.index = v.map Crossing.index) (knot : IsKnot ⟨n,front ++ u⟩) :
    jonesSecondMoment ⟨n,front ++ u⟩ - jonesSecondMoment ⟨n,front ++ v⟩ = signingDifference front u v := by
  induction u generalizing front v with
  | nil =>
    have empty := List.map_eq_nil_iff.mp same.symm
    simp [empty,signingDifference]
  | cons c u ih =>
    cases v with
    | nil => simp at same
    | cons d v =>
      obtain ⟨i,s⟩ := c
      obtain ⟨j,t⟩ := d
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨equal,same⟩ := same
      change i = j at equal
      subst j
      have step := jonesSecondMoment_change_sign front u i s t knot
      have modified : IsKnot ⟨n,(front ++ [⟨i,t⟩]) ++ u⟩ := by
        simpa only [IsKnot, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] using knot
      have rest := ih (front ++ [⟨i,t⟩]) v same modified
      simp only [List.append_assoc, List.cons_append,List.nil_append] at rest
      simp only [signingDifference]
      by_cases signs : s = t
      · subst t
        rw [ite_eq_left rfl, Int.zero_add]
        exact rest
      · rw [ite_eq_right signs]
        omega

theorem jonesSecondMoment_sub_eq_difference {u v : BraidWord n}
    (same : u.map Crossing.index = v.map Crossing.index) (knot : IsKnot ⟨n,u⟩) :
    jonesSecondMoment ⟨n,u⟩ - jonesSecondMoment ⟨n,v⟩ = secondMomentDifference u v :=
  secondMoment_eq_signingDifference [] u v same knot

/-- Two unit-Jones signings of a knot order must have zero computed difference. -/
theorem secondMomentDifference_eq_zero_of_unit {u v : BraidWord n}
    (same : u.map Crossing.index = v.map Crossing.index) (knot : IsKnot ⟨n,u⟩)
    (unitU : jonesCoefficient ⟨n,u⟩ = oneCoefficient) (unitV : jonesCoefficient ⟨n,v⟩ = oneCoefficient) :
    secondMomentDifference u v = 0 := by
  rw [← jonesSecondMoment_sub_eq_difference same knot, jonesSecondMoment_of_unit unitU,
    jonesSecondMoment_of_unit unitV, Int.sub_self]

end Jones
