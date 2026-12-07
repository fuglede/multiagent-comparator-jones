import Proofs.FiveStrandReflectedTwistPowers
import Init.GrindInstances.Ring.Fin

/-! Characteristic three constrains the twist count of a five-strand
unit-Jones knot whose power exponent is a multiple of nine. -/

namespace Jones.TL₅

open Lean.Grind TaylorFour MatrixTraceDerivatives

private abbrev InnerTaylor := TaylorFour (Fin 3)
private abbrev TwiceTaylor := TaylorFour InnerTaylor

-- The two variables separately vanish to order five. Their sum has ninth
-- power zero, and coefficients through degree eight remain detectable.
private abbrev increment : TwiceTaylor := ⟨⟨0,1,0,0,0⟩,1,0,0,0⟩
private abbrev t : TwiceTaylor := 1+increment
private abbrev ti : TwiceTaylor :=
  1-increment+increment^2-increment^3+increment^4-increment^5+increment^6-increment^7+increment^8
private abbrev unitPower := ReciprocalPower.power t ti

private theorem t_mul_ti : t*ti = 1 := by decide +kernel
private theorem unitPower_add (a b : Int) : unitPower (a+b) = unitPower a*unitPower b :=
  ReciprocalPower.power_add t ti t_mul_ti a b

private theorem unitPower_mul_nine (a : Int) : unitPower (a*9) = 1 := by
  cases a with
  | ofNat a =>
    change unitPower ((a : Int)*9) = 1
    have one : unitPower 9 = 1 := by decide +kernel
    exact (ReciprocalPower.power_mul_nat t ti t_mul_ti 9 a).trans
      ((congrArg (fun x : TwiceTaylor => x^a) one).trans (Semiring.one_pow _))
  | negSucc a =>
    rw [show Int.negSucc a*9 = (((a+1 : Nat) : Int)*(-9)) by omega]
    have one : unitPower (-9) = 1 := by decide +kernel
    exact (ReciprocalPower.power_mul_nat t ti t_mul_ti (-9) (a+1)).trans
      ((congrArg (fun x : TwiceTaylor => x^(a+1)) one).trans (Semiring.one_pow _))

private theorem unitPower_emod (a : Int) : unitPower a = unitPower (a%9) := by
  calc
    _ = unitPower (a%9 + (a/9)*9) := by rw [Int.mul_comm (a/9), Int.emod_add_mul_ediv]
    _ = _ := by rw [unitPower_add, unitPower_mul_nine, Semiring.mul_one]

private theorem unitPower_eq_of_emod_eq (a b : Int) (equal : a%9 = b%9) :
    unitPower a = unitPower b := by rw [unitPower_emod a, unitPower_emod b, equal]

private def constant (b : Fin 3) : TwiceTaylor := ⟨⟨b,0,0,0,0⟩,0,0,0,0⟩

private theorem doubleCube_constant (a : TwiceTaylor) : (a^3)^3 = constant ((a.c0.c0^3)^3) := by
  have innerChar : (3 : InnerTaylor) = 0 := by decide +kernel
  rw [cube_coefficients_char_three a innerChar,
    cube_coefficients_char_three _ innerChar]
  change (⟨(a.c0^3)^3,0,0,(0 : InnerTaylor)^3,0⟩ : TwiceTaylor) = _
  rw [cube_coefficients_char_three a.c0 (by decide +kernel),
    cube_coefficients_char_three _ (by decide +kernel)]
  simp [constant, show (0 : InnerTaylor)^3 = 0 by decide +kernel]

private theorem matrixPositivePower_nine_as_cube {ι K : Type} [CommRing K] (indices : List ι)
    (a : SqMatrix ι K) : matrixPositivePower indices (matrixPositivePower indices a 2) 2 =
      matrixPositivePower indices a 8 := by
  change matrixMul indices (matrixPositivePower indices a 2)
    (matrixMul indices (matrixPositivePower indices a 2) (matrixPositivePower indices a 2)) = _
  rw [matrixPositivePower_mul, matrixPositivePower_mul]

private theorem ninthPower_traces_constant (w : BraidWord 4) :
    let power := (List.replicate 9 w).flatten
    (∃ b, standardBurauTrace4 t ti power = constant b) ∧
      (∃ c, oneThroughLaurentTrace t ti power = constant c) := by
  have char : (3 : TwiceTaylor) = 0 := by decide +kernel
  obtain ⟨burau, through⟩ := wordPower_traces t ti w 8
  constructor
  · rw [burau, ← matrixPositivePower_nine_as_cube, matrixTrace_cube_fin4 _ char,
      matrixTrace_cube_fin4 _ char]
    exact ⟨_, doubleCube_constant _⟩
  · rw [through, ← matrixPositivePower_nine_as_cube, matrixTrace_cube_fin5 _ char,
      matrixTrace_cube_fin5 _ char]
    exact ⟨_, doubleCube_constant _⟩

private def ninthPower_scalarEquation (m : Fin 9) (b c : Fin 3) : Prop :=
  let s := t+ti
  let k : Int := m.val
  s*s-1+s*(unitPower (5*k)*constant b)+unitPower (8*k)*constant c = unitPower (-10*k)

private instance (m : Fin 9) (b c : Fin 3) : Decidable (ninthPower_scalarEquation m b c) := by
  unfold ninthPower_scalarEquation
  infer_instance

private theorem ninthPower_scalarEquation_twist (m : Fin 9) (b c : Fin 3)
    (equation : ninthPower_scalarEquation m b c) : m=2 ∨ m=7 := by
  revert m b c
  decide +kernel

/-- When nine divides the power exponent of a unit-Jones full-twisted
five-strand knot, the twist count is congruent to `2` or `-2` modulo nine. -/
theorem fullTwistCount_emod_nine_of_unitJones_fullTwisted_power
    (w : BraidWord 4) (m : Int) (n : Nat) (dvd : 9 ∣ n)
    (knot : IsKnot ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩ = oneCoefficient) :
    m%9 = 2 ∨ m%9 = 7 := by
  obtain ⟨k, factor⟩ := dvd
  let seed := (List.replicate k w).flatten
  let power := (List.replicate 9 seed).flatten
  have rep : (List.replicate n w).flatten = power := by
    dsimp [power, seed]
    rw [factor, ← List.flatten_replicate_replicate, List.flatten_flatten, List.map_replicate]
    rfl
  rw [rep] at knot unit
  have baseKnot : IsKnot ⟨4,power⟩ := (fullTwistInsertion_isKnot_iff power m).mp knot
  have wr := negativeHalfWrithe_power seed 9 baseKnot
  change -(writhe power/2) = 9*(-(writhe seed/2)) at wr
  have consequent : unitPower (-(writhe power/2+10*m)) = unitPower (-10*m) :=
    unitPower_eq_of_emod_eq _ _ (by omega)
  have equation := unitJones_fullTwistTraceConstraintInRing unitPower (ReciprocalPower.power_zero _ _)
    unitPower_add power baseKnot m unit
  simp only [unitPower, ReciprocalPower.power_one, ReciprocalPower.power_neg_one] at equation
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := ninthPower_traces_constant seed
  change standardBurauTrace4 t ti power = constant b at hb
  change oneThroughLaurentTrace t ti power = constant c at hc
  change (t+ti)*(t+ti)-1+(t+ti)*(unitPower (5*m)*standardBurauTrace4 t ti power)+
    unitPower (8*m)*oneThroughLaurentTrace t ti power = unitPower (-(writhe power/2+10*m)) at equation
  rw [hb, hc, consequent] at equation
  let u : Fin 9 := ⟨(m%9).toNat, by
    have bound := Int.emod_lt_of_pos m (by decide : (0 : Int) < 9)
    omega⟩
  have uv : (u.val : Int) = m%9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have bExp := unitPower_eq_of_emod_eq (5*m) (5*(u.val : Int)) (by rw [uv]; omega)
  have cExp := unitPower_eq_of_emod_eq (8*m) (8*(u.val : Int)) (by rw [uv]; omega)
  have rExp := unitPower_eq_of_emod_eq (-10*m) (-10*(u.val : Int)) (by rw [uv]; omega)
  rw [bExp, cExp, rExp] at equation
  rcases ninthPower_scalarEquation_twist u b c equation with two | seven
  · left
    rw [← uv, two]
    rfl
  · right
    rw [← uv, seven]
    rfl

/-- A single signed full twist of a unit-Jones knot power with odd
half-writhe can have only the exponents dividing three. -/
theorem powerExponent_dvd_three_of_unitJones_single_fullTwist_odd_halfWrithe
    (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n) (single : m = 1 ∨ m = -1)
    (knot : IsKnot ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩ = oneCoefficient)
    (oddHalfWrithe : (writhe (fullTwistInsertion (List.replicate n w).flatten m)/2) % 2 = 1) : n ∣ 3 := by
  have nine := powerExponent_dvd_nine_of_unitJones_fullTwisted_power_odd_halfWrithe
    w m n positive knot unit oddHalfWrithe
  have noNine : ¬ 9 ∣ n := by
    intro dvd
    have residue := fullTwistCount_emod_nine_of_unitJones_fullTwisted_power w m n dvd knot unit
    omega
  have small : n ≤ 9 := Nat.le_of_dvd (by decide) nine
  have reduce : ∀ d : Fin 10, d.val ∣ 9 → ¬ 9 ∣ d.val → d.val ∣ 3 := by decide +kernel
  exact reduce ⟨n, by omega⟩ nine noNine

end Jones.TL₅
