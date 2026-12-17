import ArborescentTopology.CentredJet

/-!
# Centred jet of the geometric factors of the cyclic cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

theorem difference_reverse (n : ℕ) :
    (X^n - 1 : ℚ[X]).reverse = -(X^n - 1) := by
  have t : (X^n - 1 : ℚ[X]).natDegree = n := by simpa using natDegree_X_pow_sub_C (n := n) (1:ℚ)
  rw [Polynomial.reverse,t,reflect_sub,reflect_monomial,reflect_one,revAt_le (le_refl n),
    Nat.sub_self,pow_zero,neg_sub]

theorem series_reverse (n : ℤ) : (series n).reverse = series n := by
  have t := congrArg Polynomial.reverse (series_identity n)
  have e : (X - 1 : ℚ[X]).reverse = -(X - 1) := by
    simpa using difference_reverse 1
  rw [reverse_mul_of_domain,e,difference_reverse n.natAbs,← series_identity,
    mul_neg,neg_inj] at t
  exact mul_right_cancel₀ (show (X : ℚ[X]) - 1 ≠ 0 by simpa using X_sub_C_ne_zero (1:ℚ)) t

theorem series_degree {n : ℤ} (h : n ≠ 0) : (series n).natDegree + 1 = n.natAbs := by
  have a : (X : ℚ[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℚ)
  have d : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℚ)
  rw [← d,← natDegree_mul (series_ne h) a,series_identity]
  simpa using natDegree_X_pow_sub_C (n := n.natAbs) (1:ℚ)

theorem series_derivatives (m : ℕ) :
    let p : ℚ[X] := ∑ i ∈ Finset.range m, X^i
    2 * first p = m * ((m:ℚ)-1) ∧
    3 * second p = m * ((m:ℚ)-1) * ((m:ℚ)-2) := by
  induction m with
  | zero => simp [first,second]
  | succ m ih =>
    have l : first (X^m) = m := by simp [first,derivative_X_pow]
    have q : second (X^m) = m * ((m:ℚ)-1) := by
      cases m with
      | zero => simp [second]
      | succ m => simp [second,derivative_X_pow_succ,derivative_X_pow]
    have a (p r : ℚ[X]) : first (p+r) = first p + first r := by simp [first]
    have b (p r : ℚ[X]) : second (p+r) = second p + second r := by simp [second]
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ,a,b,l,q]
    push_cast
    constructor
    · linarith [ih.1]
    linarith [ih.2]

theorem series_jet {n : ℤ} (h : n ≠ 0) : Centred (series n) ((n:ℚ)^2 - 1) := by
  have e : (n.natAbs:ℚ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr h
  have t : (n.natAbs:ℚ)^2 = (n:ℚ)^2 := by
    have e : (n.natAbs : ℤ)^2 = n^2 := by rw [Int.natCast_natAbs,sq_abs]
    have f := congrArg (fun z : ℤ => (z:ℚ)) e
    simpa only [Int.cast_pow,Int.cast_natCast] using f
  have d : degreeQ (series n) = (n.natAbs:ℚ)-1 := by
    apply eq_sub_of_add_eq
    unfold degreeQ
    exact_mod_cast series_degree h
  obtain ⟨l,r⟩ := series_derivatives n.natAbs
  refine ⟨by rw [series_eval];exact e,series_reverse n,?_,?_⟩
  · rw [series_eval,d];exact l
  rw [series_eval,d,← t,series]
  linarith

end Jones.Arborescent.Pillow.Geometry.Alexander
