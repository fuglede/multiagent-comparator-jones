import Proofs.FourStrandBurauDeterminant

namespace Jones.TL₄

open Lean.Grind

/-- The difference from the unknot Burau determinant factors into two reciprocal-power differences. -/
theorem unitJones_burauDeterminant_factorized (t : Rat) (ht : t ≠ 0) (hne : t ≠ -1)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let s := t + t⁻¹
    let k := (writhe w+1)/2
    let u := t^k + t^(-k)
    let v := t^(k-1) + t^(1-k)
    let scale := (1+t)*(1+t*t)*t^((writhe w-3)/2)
    s*(s+1)*(standardBurauDeterminantOfOneSub t t⁻¹ w - scale) =
      -scale*(u-s)*(v-s) := by
  let s := t + t⁻¹
  let k := (writhe w+1)/2
  let a := t^(k-1)
  let b := t^(1-k)
  let u := t^k + t^(-k)
  let v := t^(k-1) + t^(1-k)
  let scale := (1+t)*(1+t*t)*t^((writhe w-3)/2)
  let determinant := standardBurauDeterminantOfOneSub t t⁻¹ w
  have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at parity
  rw [length_eq_crossingCounts] at parity
  have hw := writhe_eq_crossingCounts w
  have wk : writhe w = 2*k-1 := by dsimp [k]; omega
  have ti : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have ab : a*b = 1 := by
    change t^(k-1)*t^(1-k) = 1
    rw [← Rat.zpow_add ht, show k-1+(1-k) = 0 by omega, Rat.zpow_zero]
  have powW : t^writhe w = t*a*a := by
    rw [show writhe w = 1+(k-1)+(k-1) by omega, Rat.zpow_add ht,
      Rat.zpow_add ht, Rat.zpow_one]
  have powK : t^k = t*a := by
    rw [show k = 1+(k-1) by omega, Rat.zpow_add ht, Rat.zpow_one]
  have powNegK : t^(-k) = t⁻¹*b := by
    rw [show -k = -1+(1-k) by omega, Rat.zpow_add ht, Field.zpow_neg_one]
  have powLong : t^(writhe w+k-1) = t*a*a*a := by
    rw [show writhe w+k-1 = 1+(k-1)+(k-1)+(k-1) by omega,
      Rat.zpow_add ht, Rat.zpow_add ht, Rat.zpow_add ht, Rat.zpow_one]
  have scaleEq : scale = (1+t)*s*a := by
    change (1+t)*(1+t*t)*t^((writhe w-3)/2) = _
    rw [show (writhe w-3)/2 = -1+(k-1) by omega, Rat.zpow_add ht, Field.zpow_neg_one]
    change (1+t)*(1+t*t)*(t⁻¹*a) = (1+t)*(t+t⁻¹)*a
    grind
  have eqU : u = t*a+t⁻¹*b := by dsimp only [u]; rw [powK,powNegK]
  have eqV : v = a+b := rfl
  have first : (1+t)*a*(u+v) = (s+2)*(1+t*a*a) := by
    rw [eqU,eqV]
    change (1+t)*a*(t*a+t⁻¹*b+(a+b)) = (t+t⁻¹+2)*(1+t*a*a)
    grind
  have second : a*(u*v-s) = t⁻¹*b+t*a*a*a := by
    rw [eqU,eqV]
    change a*((t*a+t⁻¹*b)*(a+b)-(t+t⁻¹)) = t⁻¹*b+t*a*a*a
    grind
  have equation := unitJones_burauDeterminant_odd_writhe t ht hne w knot unit
  change (s+1)*determinant = s*(s+2)*(1+t^writhe w)-(1+t)*(t^(-k)+t^(writhe w+k-1)) at equation
  rw [powW,powNegK,powLong, ← second] at equation
  have moved : s*(s+2)*(1+t*a*a) = s*((1+t)*a*(u+v)) := by rw [first]; grind
  rw [moved] at equation
  change s*(s+1)*(determinant-scale) = -scale*(u-s)*(v-s)
  calc
    _ = s*((s+1)*determinant) - s*(s+1)*scale := by grind
    _ = _ := by rw [equation,scaleEq]; grind

private theorem reciprocal_power_sum_lt_of_two_le (t : Rat) (aboveOne : 1 < t)
    (n : Int) (two : 2 ≤ n) : t+t⁻¹ < t^n+t^(-n) := by
  have positive : 0 < t := by grind
  have nonzero : t ≠ 0 := by grind
  let a := t^n
  let b := t^(-n)
  have ab : a*b = 1 := by
    change t^n*t^(-n) = 1
    rw [← Rat.zpow_add nonzero, Int.add_right_neg, Rat.zpow_zero]
  have power_ge_one (m : Nat) : (1 : Rat) ≤ t^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Rat.pow_succ]
      have step := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt positive)
      rw [Rat.one_mul] at step
      exact Rat.le_trans (Rat.le_of_lt aboveOne) step
  have cast : (↑(n-2).toNat : Int) = n-2 := Int.toNat_of_nonneg (by omega)
  have power : a = (t*t)*t^(n-2).toNat := by
    change t^n = _
    calc
      _ = t^(2+(↑(n-2).toNat : Int)) := congrArg (fun m : Int => t^m) (by omega)
      _ = _ := by
        rw [Rat.zpow_add nonzero, Rat.zpow_natCast,
          show t^(2:Int) = t*t by change t^(2:Nat) = _; rw [Rat.pow_succ, Rat.pow_one]]
  have large : t < a := by
    have first : t < t*t := by simpa using Rat.mul_lt_mul_of_pos_left aboveOne positive
    have second : t*t ≤ (t*t)*t^(n-2).toNat := by
      simpa using Rat.mul_le_mul_of_nonneg_left (power_ge_one (n-2).toNat)
        (Rat.mul_nonneg (Rat.le_of_lt positive) (Rat.le_of_lt positive))
    rw [power]
    grind
  have invPositive : 0 < t⁻¹ := by
    rw [← Field.zpow_neg_one t]
    exact Rat.zpow_pos positive
  have invSmall : t⁻¹ < 1 := by
    have product := Rat.mul_lt_mul_of_pos_right aboveOne invPositive
    rw [Rat.one_mul, Rat.mul_inv_cancel _ nonzero] at product
    exact product
  have bPositive : 0 < b := Rat.zpow_pos positive
  have bSmall : b < 1 := by
    have product := Rat.mul_lt_mul_of_pos_right (show 1 < a by grind) bPositive
    rwa [Rat.one_mul, ab] at product
  have invProductSmall : t⁻¹*b < 1 := by
    have product := Rat.mul_lt_mul_of_pos_right invSmall bPositive
    rw [Rat.one_mul] at product
    grind
  have factor : a+b-(t+t⁻¹) = (a-t)*(1-t⁻¹*b) := by
    have inv := Rat.mul_inv_cancel t nonzero
    grind
  have gap := Rat.mul_pos (show 0 < a-t by grind) (show 0 < 1-t⁻¹*b by grind)
  rw [← factor] at gap
  change t+t⁻¹ < a+b
  grind

private theorem reciprocal_power_sum_lt_of_large (t : Rat) (aboveOne : 1 < t)
    (n : Int) (large : n ≤ -2 ∨ 2 ≤ n) : t+t⁻¹ < t^n+t^(-n) := by
  rcases large with negative | positive
  · have bound := reciprocal_power_sum_lt_of_two_le t aboveOne (-n) (by omega)
    simpa only [Int.neg_neg, Rat.add_comm (t^(-n))] using bound
  · exact reciprocal_power_sum_lt_of_two_le t aboveOne n positive

/-- Outside the unknot writhe range, the determinant of a unit-Jones four-braid
is strictly below the unknot normalization at every rational parameter above one. -/
theorem unitJones_burauDeterminant_lt_normalization_of_large_writhe (t : Rat) (aboveOne : 1 < t)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (large : writhe w < -3 ∨ 3 < writhe w) :
    standardBurauDeterminantOfOneSub t t⁻¹ w < (1+t)*(1+t*t)*t^((writhe w-3)/2) := by
  let s := t+t⁻¹
  let k := (writhe w+1)/2
  let u := t^k+t^(-k)
  let v := t^(k-1)+t^(1-k)
  let scale := (1+t)*(1+t*t)*t^((writhe w-3)/2)
  have tPositive : 0 < t := by grind
  have nonzero : t ≠ 0 := by grind
  have regular : t ≠ -1 := by grind
  have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at parity
  rw [length_eq_crossingCounts] at parity
  have hWrithe := writhe_eq_crossingCounts w
  have uBound : k ≤ -2 ∨ 2 ≤ k := by dsimp [k]; omega
  have vBound : k-1 ≤ -2 ∨ 2 ≤ k-1 := by dsimp [k]; omega
  have uLarge : s < u := reciprocal_power_sum_lt_of_large t aboveOne k uBound
  have vLarge : s < v := by
    simpa only [show -(k-1) = 1-k by omega] using
      reciprocal_power_sum_lt_of_large t aboveOne (k-1) vBound
  have invPositive : 0 < t⁻¹ := by
    rw [← Field.zpow_neg_one t]
    exact Rat.zpow_pos tPositive
  have sPositive : 0 < s := by dsimp [s]; grind
  have scalePositive : 0 < scale := by
    have squarePositive := Rat.mul_pos tPositive tPositive
    exact Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (Rat.zpow_pos tPositive)
  have equation := unitJones_burauDeterminant_factorized t nonzero regular w knot unit
  change s*(s+1)*(standardBurauDeterminantOfOneSub t t⁻¹ w-scale) = -scale*(u-s)*(v-s) at equation
  have rhs : -scale*(u-s)*(v-s) < 0 := by
    have first := (Rat.mul_neg_iff_of_pos_right (show 0 < u-s by grind)).mpr (show -scale < 0 by grind)
    exact (Rat.mul_neg_iff_of_pos_right (show 0 < v-s by grind)).mpr first
  rw [← equation] at rhs
  have negative := (Rat.mul_neg_iff_of_pos_left (Rat.mul_pos sPositive (show 0 < s+1 by grind))).mp rhs
  grind

/-- At each rational parameter above one, a unit-Jones four-braid has the
unknot determinant exactly when its writhe lies in the unknot range. -/
theorem unitJones_burauDeterminant_eq_normalization_iff (t : Rat) (aboveOne : 1 < t)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    standardBurauDeterminantOfOneSub t t⁻¹ w = (1+t)*(1+t*t)*t^((writhe w-3)/2) ↔
      -3 ≤ writhe w ∧ writhe w ≤ 3 := by
  constructor
  · intro equality
    by_cases small : -3 ≤ writhe w ∧ writhe w ≤ 3
    · exact small
    · have strict := unitJones_burauDeterminant_lt_normalization_of_large_writhe t aboveOne w knot unit (by omega)
      rw [equality] at strict
      exact False.elim (Rat.lt_irrefl strict)
  · rintro ⟨low, high⟩
    exact unitJones_burauDeterminant_of_small_writhe t (by grind) (by grind) w knot unit low high

end Jones.TL₄
