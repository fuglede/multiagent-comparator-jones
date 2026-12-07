import Proofs.FourStrandNormalizedBurau
import Proofs.SparseLaurentSeparation

/-!
# Four-strand Fox coloring determinant

The determinant of the fixed-color equations is a Laurent polynomial before
specialization. Its agreement with the normalized Burau formula at positive
parameters determines its value at the Fox coloring parameter.
-/

namespace Jones.TL₄

open SparseLaurent Lean.Grind

private def IsLaurentFunction (f : Rat → Rat) : Prop :=
  ∃ p : Polynomial, ∀ t : Rat, t ≠ 0 → evaluate t p = f t

private theorem laurent_monomial (c k : Int) :
    IsLaurentFunction (fun t => (c : Rat)*t^k) := by
  refine ⟨[(k,c)], ?_⟩
  intro t _
  simp [evaluate, Rat.add_zero]

private theorem laurent_constant (c : Int) : IsLaurentFunction (fun _ => (c : Rat)) := by
  simpa only [Rat.zpow_zero, Rat.mul_one] using laurent_monomial c 0

private theorem laurent_add {f g : Rat → Rat} (hf : IsLaurentFunction f) (hg : IsLaurentFunction g) :
    IsLaurentFunction (fun t => f t+g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨addShift p q 0 1, fun t ht => ?_⟩
  rw [evaluate_addShift _ ht, hp t ht, hq t ht]
  simp

private theorem laurent_sub {f g : Rat → Rat} (hf : IsLaurentFunction f) (hg : IsLaurentFunction g) :
    IsLaurentFunction (fun t => f t-g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨addShift p q 0 (-1), fun t ht => ?_⟩
  rw [evaluate_addShift _ ht, hp t ht, hq t ht]
  simp [Rat.sub_eq_add_neg]
  grind

private theorem evaluate_product (t : Rat) (ht : t ≠ 0) (p q acc : Polynomial) :
    evaluate t (q.foldl (fun r (e,c) => addShift r p e c) acc) =
      evaluate t acc+evaluate t p*evaluate t q := by
  induction q generalizing acc with
  | nil => simp [evaluate, Rat.mul_zero, Rat.add_zero]
  | cons term tail ih =>
    obtain ⟨e,c⟩ := term
    rw [List.foldl_cons, ih, evaluate_addShift _ ht]
    change _ = evaluate t acc+evaluate t p*((c : Rat)*t^e+evaluate t tail)
    grind

private theorem laurent_mul {f g : Rat → Rat} (hf : IsLaurentFunction f) (hg : IsLaurentFunction g) :
    IsLaurentFunction (fun t => f t*g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨q.foldl (fun r (e,c) => addShift r p e c) [], fun t ht => ?_⟩
  rw [evaluate_product _ ht, hp t ht, hq t ht]
  simp [evaluate, Rat.zero_add]

private theorem laurent_one : IsLaurentFunction (fun _ => 1) := by
  simpa using laurent_constant 1

private theorem laurent_param : IsLaurentFunction (fun t => t) := by
  simpa using laurent_monomial 1 1

private theorem laurent_inv : IsLaurentFunction (fun t => t⁻¹) := by
  simpa [Field.zpow_neg_one] using laurent_monomial 1 (-1)

private theorem laurent_color_crossing (c : Crossing 3) (u : Fin 4 → Rat → Rat)
    (hu : ∀ i, IsLaurentFunction (u i)) (j : Fin 4) :
    IsLaurentFunction (fun t => linearColorCrossing t t⁻¹ c (fun i => u i t) j) := by
  unfold linearColorCrossing
  dsimp only
  by_cases left : j = c.index.castSucc
  · simp only [ite_eq_left left]
    cases sign : c.sign
    · exact laurent_add (laurent_mul (laurent_sub laurent_one laurent_param) (hu _))
        (laurent_mul laurent_param (hu _))
    · exact hu _
  · simp only [ite_eq_right left]
    by_cases right : j = c.index.succ
    · simp only [ite_eq_left right]
      cases sign : c.sign
      · exact hu _
      · exact laurent_add (laurent_mul laurent_inv (hu _))
          (laurent_mul (laurent_sub laurent_one laurent_inv) (hu _))
    · simpa only [ite_eq_right right] using hu j

private theorem laurent_color_word (w : BraidWord 3) (u : Fin 4 → Rat → Rat)
    (hu : ∀ i, IsLaurentFunction (u i)) (j : Fin 4) :
    IsLaurentFunction (fun t => linearColorWord t t⁻¹ w (fun i => u i t) j) := by
  induction w generalizing u with
  | nil => exact hu j
  | cons c w ih =>
    exact ih (fun i t => linearColorCrossing t t⁻¹ c (fun k => u k t) i)
      (laurent_color_crossing c u hu)

private theorem laurent_basis (i j : Fin 3) : IsLaurentFunction (fun _ => supported j 1 i) := by
  by_cases h : i = j
  · simpa [supported, h] using laurent_one
  · simp only [supported, ite_eq_right h]
    simpa using laurent_constant 0

private theorem laurent_fixed_matrix (w : BraidWord 3) (i j : Fin 3) :
    IsLaurentFunction (fun t => linearColorFixedMatrix t t⁻¹ w i j) := by
  have final (k : Fin 4) : IsLaurentFunction (fun t =>
      linearColorWord t t⁻¹ w (colorsFromDifferences (supported j 1)) k) := by
    apply laurent_color_word
    intro k
    unfold colorsFromDifferences
    split
    · exact laurent_add (laurent_add (laurent_basis 0 j) (laurent_basis 1 j)) (laurent_basis 2 j)
    · split
      · exact laurent_add (laurent_basis 1 j) (laurent_basis 2 j)
      · split
        · exact laurent_basis 2 j
        · simpa using laurent_constant 0
  unfold linearColorFixedMatrix
  dsimp only
  by_cases first : i = 0
  · simpa only [ite_eq_left first] using final 3
  · simp only [ite_eq_right first, colorDifferences]
    exact laurent_sub (laurent_basis i j) (laurent_sub (final _) (final _))

private theorem laurent_fixed_determinant (w : BraidWord 3) :
    IsLaurentFunction (fun t => linearColorFixedDeterminant t t⁻¹ w) := by
  change IsLaurentFunction (fun t =>
    let m := linearColorFixedMatrix t t⁻¹ w
    m 0 0*(m 1 1*m 2 2-m 2 1*m 1 2)+m 1 0*(m 2 1*m 0 2-m 0 1*m 2 2)+
      m 2 0*(m 0 1*m 1 2-m 1 1*m 0 2))
  dsimp only
  repeat first | apply laurent_fixed_matrix | apply laurent_add | apply laurent_sub | apply laurent_mul

/-- The normalized fixed-color determinant formula extends to every nonzero
rational parameter, including the Fox coloring specialization. -/
theorem unitJones_linearColorFixedDeterminant (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (t : Rat) (ht : t ≠ 0) :
    linearColorFixedDeterminant t t⁻¹ w = t^((writhe w-3)/2)*
      evaluate t (normalizedBurauLaurent ((writhe w).natAbs/2)) := by
  obtain ⟨p,hp⟩ := laurent_fixed_determinant w
  change ∀ a : Rat, a ≠ 0 → evaluate a p = linearColorFixedDeterminant a a⁻¹ w at hp
  let k := (writhe w-3)/2
  let n := (writhe w).natAbs/2
  let q := addShift [] (normalizedBurauLaurent n) k 1
  have hq (a : Rat) (ha : a ≠ 0) : evaluate a q = a^k*evaluate a (normalizedBurauLaurent n) := by
    change evaluate a (addShift [] (normalizedBurauLaurent n) k 1) = _
    rw [evaluate_addShift _ ha]
    simp [evaluate, Rat.zero_add]
  have coeff : coefficient p = coefficient q := by
    apply coefficient_eq_of_positive_evaluations
    intro a positive
    have nonzero : a ≠ 0 := Rat.ne_of_gt positive
    have regular : a ≠ -1 := by grind
    have h := unitJones_normalizedBurauLaurent a nonzero regular w knot unit
    rw [standardBurauDeterminantOfOneSub_eq_linearColorFixedDeterminant a a⁻¹
      (Rat.mul_inv_cancel _ nonzero)] at h
    have square := OrderedRing.sq_nonneg (a := a)
    have factor : (1+a)*(1+a*a) ≠ 0 := by grind
    have shape : (1+a)*(1+a*a)*linearColorFixedDeterminant a a⁻¹ w =
        (1+a)*(1+a*a)*(a^k*evaluate a (normalizedBurauLaurent n)) := by
      simpa only [k, n, Rat.mul_assoc] using h
    rw [hp a nonzero, hq a nonzero]
    grind
  rw [← hp t ht, evaluate_congr t (congrFun coeff), hq t ht]

/-- At the Fox coloring parameter the determinant is the writhe-dependent
sign `(-1)^((writhe-3)/2)`. -/
theorem unitJones_linearColorFixedDeterminant_atMinusOne (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    linearColorFixedDeterminant (-1 : Rat) (-1) w = (-1 : Rat)^((writhe w-3)/2) := by
  have h := unitJones_linearColorFixedDeterminant w knot unit (-1) (by decide)
  simpa only [show (-1 : Rat)⁻¹ = -1 by decide +kernel,
    normalizedBurauLaurent_atMinusOne, Rat.mul_one] using h

/-- The integer matrix of Fox fixed-color equations is unimodular for a
four-strand knot with unit Jones polynomial. -/
theorem unitJones_foxFixedDeterminant_isUnit (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    linearColorFixedDeterminant (-1 : Int) (-1) w = 1 ∨
      linearColorFixedDeterminant (-1 : Int) (-1) w = -1 := by
  let k := (writhe w-3)/2
  have h := linearColorFixedDeterminant_cast (K := Rat) (-1) (-1) w
  simp only [Rat.intCast_neg, Rat.intCast_ofNat, unitJones_linearColorFixedDeterminant_atMinusOne
    w knot unit] at h
  change (IntCast.intCast (linearColorFixedDeterminant (-1 : Int) (-1) w) : Rat) = (-1 : Rat)^k at h
  by_cases even : k % 2 = 0
  · have exponent : k = 2*(k/2) := by omega
    rw [exponent, minusOne_evenExponent] at h
    exact .inl (Rat.intCast_inj.mp h)
  · have exponent : k = 2*(k/2)+1 := by omega
    rw [exponent, Rat.zpow_add (by decide : (-1 : Rat) ≠ 0), minusOne_evenExponent,
      Rat.zpow_one, Rat.one_mul] at h
    exact .inr (Rat.intCast_inj.mp h)

/-- A four-strand knot with unit Jones polynomial has only constant Fox
colorings. This applies over every commutative coefficient ring. -/
theorem unitJones_foxColoring_constant {K : Type} [CommRing K] (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (u : Fin 4 → K) (fixed : linearColorWord (-1) (-1) w u = u) :
    ∀ j, u j = u 3 := by
  apply linearColorWord_eq_const_of_fixedDeterminant (-1) (-1) w u fixed
  have cast := linearColorFixedDeterminant_cast (K := K) (-1) (-1) w
  simp only [Ring.intCast_neg, Ring.intCast_one] at cast
  rw [← cast]
  rcases unitJones_foxFixedDeterminant_isUnit w knot unit with h | h
  · exact .inl (by rw [h]; exact Ring.intCast_one)
  · refine .inr ?_
    rw [h]
    exact (Ring.intCast_neg 1).trans (congrArg Neg.neg Ring.intCast_one)

end Jones.TL₄
