import Proofs.FiveStrandPowerTraceCoefficients
import Proofs.FiveStrandReflectedTwistPowers

/-! Laurent support of power traces forces an extremal writhe when a
five-strand full-twisted power has a power divisor coprime to six. -/

namespace Jones.TL₅

open SparseLaurent Lean.Grind

private theorem dvd_cancel_shifted_degree {d : Nat} {degree coeff replacement scale shift weight : Int}
    (degreeDvd : (d : Int) ∣ degree*coeff) (shiftDvd : (d : Int) ∣ shift)
    (sum : scale*degree+weight*shift = replacement)
    (coprime : replacement.natAbs.Coprime d) : (d : Int) ∣ coeff := by
  apply dvd_cancel_coprime_factor coprime
  obtain ⟨a,ha⟩ := degreeDvd
  obtain ⟨b,hb⟩ := shiftDvd
  refine ⟨scale*a+weight*b*coeff, ?_⟩
  calc
    replacement*coeff = scale*(degree*coeff)+weight*shift*coeff := by rw [← sum]; grind only
    _ = _ := by rw [ha,hb]; grind only

private theorem writhe_of_twist_power_residue (w : BraidWord 4) (m : Int) (n d : Nat) (s : Sign)
    (positive : 0 < n) (large : 1 < d) (factor : d ∣ n) (coprime : d.Coprime 6)
    (shift : (d : Int) ∣ 5*m-s.exponent)
    (knot : IsKnot ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩ = oneCoefficient) :
    writhe (fullTwistInsertion (List.replicate n w).flatten m) = 4*s.exponent := by
  let power := (List.replicate n w).flatten
  let e := -2*s.exponent
  let lp := e-5*m+1
  let lm := e-5*m-1
  let lc := e-8*m
  let b₁ := coefficient (burauTracePolynomial power) lp
  let b₂ := coefficient (burauTracePolynomial power) lm
  let c := coefficient (oneThroughTracePolynomial power) lc
  have baseKnot : IsKnot ⟨4,power⟩ := (fullTwistInsertion_isKnot_iff power m).mp knot
  have dPower : (d : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr factor
  have anyCoprime (a : Int) (dvd : a.natAbs ∣ 36) : a.natAbs.Coprime d :=
    ((coprime.pow_right 2).coprime_dvd_right dvd).symm
  have h₁ : (d : Int) ∣ b₁ := by
    have div : (d : Int) ∣ lp*b₁ := Int.dvd_trans dPower (power_dvd_eulerTraceCoefficients w n positive lp).1
    have eq : 1*lp+1*(5*m-s.exponent) = -3*s.exponent+1 := by dsimp [lp,e]; omega
    exact dvd_cancel_shifted_degree div shift eq (anyCoprime _ (by cases s <;> decide))
  have h₂ : (d : Int) ∣ b₂ := by
    have div : (d : Int) ∣ lm*b₂ := Int.dvd_trans dPower (power_dvd_eulerTraceCoefficients w n positive lm).1
    have eq : 1*lm+1*(5*m-s.exponent) = -3*s.exponent-1 := by dsimp [lm,e]; omega
    exact dvd_cancel_shifted_degree div shift eq (anyCoprime _ (by cases s <;> decide))
  have h₃ : (d : Int) ∣ c := by
    have div : (d : Int) ∣ lc*c := Int.dvd_trans dPower (power_dvd_eulerTraceCoefficients w n positive lc).2
    have eq : 5*lc+8*(5*m-s.exponent) = -18*s.exponent := by dsimp [lc,e]; omega
    exact dvd_cancel_shifted_degree div shift eq (anyCoprime _ (by cases s <;> decide))
  have e_eq : e = -(writhe power/2+10*m) := by
    by_cases equal : e = -(writhe power/2+10*m)
    · exact equal
    exfalso
    have constant : coefficient [(-2,1),(0,1),(2,1)] e = 1 := by cases s <;> decide +kernel
    have eq := unitJones_fullTwist_trace_coefficient power baseKnot m e unit
    rw [constant, ite_eq_right equal] at eq
    change 1+b₁+b₂+c = 0 at eq
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    obtain ⟨f,hf⟩ := h₃
    have one : (d : Int) ∣ 1 := ⟨-a-b-f, by rw [ha,hb,hf] at eq; grind only⟩
    have bound := Int.le_of_dvd (by decide : (0 : Int) < 1) one
    omega
  have even := writhe_even_of_knot power baseKnot
  change writhe (fullTwistInsertion power m) = 4*s.exponent
  rw [writhe_fullTwistInsertion]
  dsimp only [e] at e_eq
  omega

/-- At a divisor of the power exponent coprime to six, five times the twist
index is congruent to the writhe divided by four, which is `1` or `-1`. -/
theorem writhe_and_fullTwist_residue_of_unitJones_power_of_coprime_divisor
    (w : BraidWord 4) (m : Int) (n d : Nat) (positive : 0 < n) (large : 1 < d)
    (factor : d ∣ n) (coprime : d.Coprime 6)
    (knot : IsKnot ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩ = oneCoefficient) :
    ∃ s : Sign, writhe (fullTwistInsertion (List.replicate n w).flatten m) = 4*s.exponent ∧
      (d : Int) ∣ 5*m-s.exponent := by
  have modular : (d : Int) ∣ (-6)*((5*m-1)*(5*m+1)) := by
    rw [show (-6)*((5*m-1)*(5*m+1)) = 6-150*m*m by grind only]
    exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr factor)
      (powerExponent_dvd_of_unitJones_fullTwisted_power w m n positive knot unit)
  have negSix : (-6 : Int).natAbs.Coprime d := by
    rw [show (-6 : Int).natAbs = 6 by decide]
    exact coprime.symm
  have product : (d : Int) ∣ (5*m-1)*(5*m+1) := dvd_cancel_coprime_factor negSix modular
  let g := d.gcd (5*m-1).natAbs
  have gFactor : g ∣ d := Nat.gcd_dvd_left ..
  have gPos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases one : g = 1
  · have right : (d : Int) ∣ 5*m+1 := dvd_cancel_coprime_factor
        ((Nat.coprime_iff_gcd_eq_one.mpr one).symm) product
    have residue : (d : Int) ∣ 5*m-Sign.negative.exponent := by exact right
    exact ⟨.negative, writhe_of_twist_power_residue w m n d .negative positive large factor coprime
      residue knot unit, residue⟩
  · have gd : (g : Int) ∣ 5*m-1 := by
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_natCast]
      exact Nat.gcd_dvd_right ..
    have residue : (g : Int) ∣ 5*m-Sign.positive.exponent := gd
    have positiveWrithe := writhe_of_twist_power_residue w m n g .positive positive (by omega)
      (Nat.dvd_trans gFactor factor) (coprime.coprime_dvd_left gFactor) residue knot unit
    have rightCoprime : (5*m+1).natAbs.Coprime d := by
      let h := d.gcd (5*m+1).natAbs
      have hd : h ∣ d := Nat.gcd_dvd_left ..
      have hp : 0 < h := Nat.gcd_pos_of_pos_left _ (by omega)
      suffices trivial : h = 1 from (Nat.coprime_iff_gcd_eq_one.mpr trivial).symm
      by_cases trivial : h = 1
      · exact trivial
      exfalso
      have residueH : (h : Int) ∣ 5*m-Sign.negative.exponent := by
        change (h : Int) ∣ 5*m+1
        apply Int.natAbs_dvd_natAbs.mp
        rw [Int.natAbs_natCast]
        exact Nat.gcd_dvd_right ..
      have negativeWrithe := writhe_of_twist_power_residue w m n h .negative positive (by omega)
        (Nat.dvd_trans hd factor) (coprime.coprime_dvd_left hd) residueH knot unit
      rw [positiveWrithe] at negativeWrithe
      exact (by decide : (4 : Int) ≠ -4) negativeWrithe
    have fullResidue : (d : Int) ∣ 5*m-Sign.positive.exponent := by
      change (d : Int) ∣ 5*m-1
      exact dvd_cancel_coprime_factor rightCoprime (by rwa [Int.mul_comm])
    exact ⟨.positive, positiveWrithe, fullResidue⟩

/-- A five-strand full-twisted unit-Jones power has writhe of absolute
value four if its exponent has a nontrivial divisor coprime to six. -/
theorem writhe_abs_four_of_unitJones_fullTwisted_power_of_coprime_divisor
    (w : BraidWord 4) (m : Int) (n d : Nat) (positive : 0 < n) (large : 1 < d)
    (factor : d ∣ n) (coprime : d.Coprime 6)
    (knot : IsKnot ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩ = oneCoefficient) :
    (writhe (fullTwistInsertion (List.replicate n w).flatten m)).natAbs = 4 := by
  obtain ⟨s,writheEq,_⟩ := writhe_and_fullTwist_residue_of_unitJones_power_of_coprime_divisor
    w m n d positive large factor coprime knot unit
  rw [writheEq]
  cases s <;> decide

end Jones.TL₅
