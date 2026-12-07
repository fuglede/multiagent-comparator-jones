import Proofs.SparseLaurentSeparation

/-! Exponent rescaling preserves separation of integer Laurent polynomials. -/

namespace Jones.SparseLaurent

theorem rat_zpow_comp (a : Rat) (ha : a ≠ 0) (e n : Int) :
    (a^e)^n = a^(e*n) := by
  have natural (j : Nat) : (a^e)^j = a^(e*(j : Int)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Rat.pow_succ, ih, Int.natCast_succ, Int.mul_add, Int.mul_one, Rat.zpow_add ha]
  cases n with
  | ofNat j => exact natural j
  | negSucc j =>
    rw [show Int.negSucc j = -((j+1 : Nat) : Int) by omega, Rat.zpow_neg, Rat.zpow_natCast,
      natural, Int.mul_neg, Rat.zpow_neg]

private def rescale (m : Int) (p : Polynomial) : Polynomial :=
  p.map fun (e, c) => (m*e,c)

private theorem evaluate_rescale (a : Rat) (ha : a ≠ 0) (m : Int) (p : Polynomial) :
    evaluate a (rescale m p) = evaluate (a^m) p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    change (c : Rat)*a^(m*e) + evaluate a (rescale m p) =
      (c : Rat)*(a^m)^e + evaluate (a^m) p
    rw [rat_zpow_comp a ha, ih]

private theorem coefficient_rescale (p : Polynomial) (m : Int) (hm : m ≠ 0) (e : Int) :
    coefficient (rescale m p) (m*e) = coefficient p e := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨f,c⟩ := term
    have eq : m*e = m*f ↔ e = f := ⟨Int.eq_of_mul_eq_mul_left hm, fun h => h ▸ rfl⟩
    change (if m*e = m*f then c else 0) + coefficient (rescale m p) (m*e) =
      (if e = f then c else 0) + coefficient p e
    simp only [eq, ih]

/-- Evaluations at fixed nonzero powers of all nonzero rationals separate Laurent polynomials. -/
theorem coefficient_eq_of_power_evaluations (p q : Polynomial) (m : Int) (hm : m ≠ 0)
    (equal : ∀ a : Rat, a ≠ 0 → evaluate (a^m) p = evaluate (a^m) q) :
    coefficient p = coefficient q := by
  have rescaled : coefficient (rescale m p) = coefficient (rescale m q) := by
    apply coefficient_eq_of_evaluations
    intro a ha
    rw [evaluate_rescale a ha, evaluate_rescale a ha]
    exact equal a ha
  funext e
  have same := congrFun rescaled (m*e)
  rwa [coefficient_rescale _ _ hm, coefficient_rescale _ _ hm] at same

end Jones.SparseLaurent
