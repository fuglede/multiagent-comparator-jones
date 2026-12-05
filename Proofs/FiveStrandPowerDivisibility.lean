import Proofs.FiveStrandTracePowers
import Proofs.FiveStrandBurauAtOne
import Proofs.ClosurePower

/-! A five-strand knot with unit Jones polynomial represented by an ordinary
positive power has a power exponent dividing six. -/

namespace Jones.TL₅

open Lean.Grind SparseLaurent MatrixTraceDerivatives

attribute [local instance] Lean.Grind.Ring.intCast

private theorem atOne_weightedEval_value (p : Polynomial) :
    (weightedEval monomialAtOne p).value.value = weightedEval (fun _ => (1 : Int)) p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    change c*1+(weightedEval monomialAtOne p).value.value = c*1+weightedEval (fun _ => (1 : Int)) p
    rw [ih]

private theorem atOne_burau_value (w : BraidWord 4) :
    (standardBurauTrace4 (monomialAtOne 1) (monomialAtOne (-1)) w).value.value =
      standardBurauTrace4 (1 : Int) 1 w := by
  rw [← weightedEval_burauTracePolynomial monomialAtOne rfl monomialAtOne_add,
    atOne_weightedEval_value, weightedEval_burauTracePolynomial _ rfl]
  intro a b
  decide +kernel

private theorem normalize_second (b c : SecondJet) :
    let s := monomialAtOne 1+monomialAtOne (-1)
    (s*s-1+s*b+c).slope.slope = 8+2*b.slope.slope+2*b.value.value+c.slope.slope := by
  dsimp only
  simp only [jetSlope_add, jetSlope_sub, jetSlope_mul, jetValue_add, monomialAtOne]
  change _ - (0 : Int) + _ + _ = _
  grind

private theorem writhe_append (u v : BraidWord 4) : writhe (u++v) = writhe u + writhe v := by
  induction u with
  | nil => simp [writhe]
  | cons c u ih =>
    change c.sign.exponent+writhe (u++v) = c.sign.exponent+writhe u+writhe v
    rw [ih, Int.add_assoc]

private theorem writhe_power (w : BraidWord 4) (m : Nat) :
    writhe (List.replicate m w).flatten = (m : Int)*writhe w := by
  induction m with
  | zero => simp [writhe]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, writhe_append, ih, Int.natCast_succ,
      Int.add_mul, Int.one_mul, Int.add_comm]

/-- The normalized Jones writhe exponent scales with a power that closes to a knot. -/
theorem negativeHalfWrithe_power (w : BraidWord 4) (m : Nat)
    (knot : IsKnot ⟨4,(List.replicate m w).flatten⟩) :
    -(writhe (List.replicate m w).flatten/2) = (m : Int)*(-(writhe w/2)) := by
  have writheEven := writhe_even_of_knot w (ClosurePermutation.isKnot_of_power w m knot)
  have even : (2 : Int) ∣ writhe w := Int.dvd_of_emod_eq_zero writheEven
  rw [writhe_power, Int.mul_ediv_assoc _ even, Int.neg_mul_eq_mul_neg]

/-- The power exponent of a five-strand unit-Jones knot divides six. -/
theorem powerExponent_dvd_six_of_unitJones (w : BraidWord 4) (m : Nat)
    (knot : IsKnot ⟨4,(List.replicate m w).flatten⟩)
    (unit : jonesCoefficient ⟨4,(List.replicate m w).flatten⟩ = oneCoefficient) : (m : Int) ∣ 6 := by
  cases m with
  | zero =>
    have noFixed := standardBurauTrace4_at_one_of_knot (K := Int) [] knot
    exact False.elim ((by decide : standardBurauTrace4 (1 : Int) 1 [] ≠ -1) noFixed)
  | succ m =>
    let power := (List.replicate (m+1) w).flatten
    let b := standardBurauTrace4 (monomialAtOne 1) (monomialAtOne (-1)) power
    let c := oneThroughLaurentTrace (monomialAtOne 1) (monomialAtOne (-1)) power
    let exponent := -(writhe power/2)
    have exponent_dvd : (m+1 : Int) ∣ exponent :=
      ⟨-(writhe w/2), negativeHalfWrithe_power w (m+1) knot⟩
    have base := unitJones_traceConstraintInRing monomialAtOne rfl monomialAtOne_add power knot unit
    have difference : 8+2*b.slope.slope+2*b.value.value+c.slope.slope = exponent*(exponent-1) := by
      have equality := congrArg (fun x : SecondJet => x.slope.slope) base
      change (let s := monomialAtOne 1+monomialAtOne (-1); (s*s-1+s*b+c).slope.slope) = _ at equality
      rwa [normalize_second] at equality
    have bValue : b.value.value = -1 := by
      exact (atOne_burau_value power).trans (standardBurauTrace4_at_one_of_knot power knot)
    obtain ⟨traceB, traceC⟩ := wordPower_traces (monomialAtOne 1) (monomialAtOne (-1)) w m
    have bDvd : (m+1 : Int) ∣ b.slope.slope := by
      change (m+1 : Int) ∣ (standardBurauTrace4 (monomialAtOne 1) (monomialAtOne (-1)) power).slope.slope
      rw [traceB]
      exact (trace_power_divisibility ..).2.2
    have cDvd : (m+1 : Int) ∣ c.slope.slope := by
      change (m+1 : Int) ∣ (oneThroughLaurentTrace (monomialAtOne 1) (monomialAtOne (-1)) power).slope.slope
      rw [traceC]
      exact (trace_power_divisibility ..).2.2
    have rhsDvd : (m+1 : Int) ∣ exponent*(exponent-1) := by
      obtain ⟨factor, equality⟩ := exponent_dvd
      refine ⟨factor*(exponent-1), ?_⟩
      rw [← Int.mul_assoc, ← equality]
    obtain ⟨bFactor, bEq⟩ := bDvd
    obtain ⟨cFactor, cEq⟩ := cDvd
    obtain ⟨rFactor, rEq⟩ := rhsDvd
    refine ⟨rFactor-2*bFactor-cFactor, ?_⟩
    rw [Int.natCast_succ]
    rw [bValue, bEq, cEq, rEq] at difference
    grind

/-- The remaining exponents for a five-strand unit-Jones knot that is a power. -/
theorem powerExponent_cases_of_unitJones (w : BraidWord 4) (m : Nat)
    (knot : IsKnot ⟨4,(List.replicate m w).flatten⟩)
    (unit : jonesCoefficient ⟨4,(List.replicate m w).flatten⟩ = oneCoefficient) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 := by
  have divisor := powerExponent_dvd_six_of_unitJones w m knot unit
  have bound : (m : Int) ≤ 6 := Int.le_of_dvd (by decide) divisor
  have candidates : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ ((0 : Int) ∣ 6)) divisor)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact False.elim ((by decide : ¬ ((4 : Int) ∣ 6)) divisor)
  · exact False.elim ((by decide : ¬ ((5 : Int) ∣ 6)) divisor)
  · exact Or.inr (Or.inr (Or.inr rfl))

end Jones.TL₅
