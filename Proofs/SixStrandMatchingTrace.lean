import Proofs.SixStrandMatchingModel
import Proofs.FiniteMatchingTrace

/-!
# Exact integer Jones evaluation on six strands

At bracket parameter two the loop value is (-17/4). Scale each row
by eight and the final closure by (4^6). The factors of four clear
all denominators without division in the transfer.
-/

namespace Jones.TL₆

open BoundaryMatchingTransfer

private def crossingWeight : Sign → Bool → Int
  | .positive, false | .negative, true => 4
  | _, _ => 1

private def scaledWeight (s : Sign) (cap : Bool) (loops : Nat) : Int :=
  crossingWeight s cap * (-17 : Int)^loops * (4 : Int)^(1-loops)

private def scaledClosure (circles : Nat) : Int :=
  (-17 : Int)^circles * (4 : Int)^(6-circles)

private def traceTable (w : BraidWord 5) : Vector Int 132 :=
  traceVector model scaledWeight scaledClosure w

/-- The scaled, unnormalized trace at bracket parameter two. -/
def integerTrace (w : BraidWord 5) : Int := (traceTable w)[model.identity.val]

private theorem scaledWeight_correct (s : Sign) (cap : Bool) (loops : Nat) (bound : loops ≤ 1) :
    (scaledWeight s cap loops : Rat) = 8 * smoothingWeight 2 s cap loops := by
  have size : loops = 0 ∨ loops = 1 := by omega
  rcases size with rfl | rfl <;> cases s <;> cases cap <;> decide +kernel

private theorem scaledClosure_correct (circles : Nat) (bound : circles ≤ 6) :
    (scaledClosure circles : Rat) = (4 : Rat)^6 * TwoPassTrace.loopValue 2 ^ circles := by
  have check : ∀ i : Fin 7, (scaledClosure i.val : Rat) =
      (4 : Rat)^6 * TwoPassTrace.loopValue 2 ^ i.val := by decide +kernel
  exact check ⟨circles,by omega⟩

private theorem collect_scale (a b p q x y : Rat) :
    8*a*(p*q*x) + 8*b*(p*q*y) = (p*8)*q*(a*x+b*y) := by grind

set_option maxRecDepth 4096 in
private theorem traceTable_correct (w : BraidWord 5) (m : Matching) :
    ((traceTable w)[m.val] : Rat) =
      (8 : Rat)^w.length * (4 : Rat)^6 * (rationalTrace model 2 w)[m.val] := by
  induction w generalizing m with
  | nil =>
    obtain ⟨i,hi⟩ := m
    simp only [traceTable,rationalTrace,traceVector,Vector.getElem_ofFn,List.length_nil,
      Rat.pow_zero,Rat.one_mul]
    exact scaledClosure_correct (closes ⟨i,hi⟩) (closes_bounds ⟨i,hi⟩).2
  | cons c w ih =>
    obtain ⟨i,hi⟩ := m
    simp only [traceTable,rationalTrace,traceVector,Vector.getElem_ofFn,List.length_cons,
      Rat.intCast_mul,Rat.intCast_add] at ih ⊢
    rw [ih,ih]
    have bound (cap : Bool) : (model.appendSmoothing ⟨i,hi⟩ (c.index,cap)).1 ≤ 1 :=
      appendSmoothing_loops_le_one ⟨i,hi⟩ (c.index,cap)
    rw [scaledWeight_correct _ _ _ (bound false),scaledWeight_correct _ _ _ (bound true),
      Rat.pow_succ (8 : Rat) w.length]
    exact collect_scale _ _ _ _ _ _

/-- A unit Jones polynomial has this trace after scaling. Each positive
crossing contributes (-64) and each negative crossing contributes (-1). -/
def unitTraceTarget : BraidWord 5 → Int
  | [] => -17408
  | c :: w => (if c.sign = .positive then -64 else -1) * unitTraceTarget w

private theorem normalize_cons (c : Crossing 5) (w : BraidWord 5) :
    TwoPassTrace.normalize 2 (c :: w) =
      (if c.sign = .positive then (-1/8 : Rat) else -8) * TwoPassTrace.normalize 2 w := by
  have writhe : Khovanov.writhe (c :: w) = c.sign.exponent + Khovanov.writhe w := rfl
  unfold TwoPassTrace.normalize Khovanov.paritySign
  rw [writhe,Int.mul_add,Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have scale : (2 : Rat)^(-3*c.sign.exponent) =
      (if c.sign = .positive then (1/8 : Rat) else 8) := by
    cases c.sign <;> decide +kernel
  have opposite : (c.sign.exponent + Khovanov.writhe w) % 2 = 0 ↔
      Khovanov.writhe w % 2 ≠ 0 := by
    cases c.sign <;> simp [Sign.exponent] <;> omega
  rw [scale]
  simp only [opposite]
  by_cases even : Khovanov.writhe w % 2 = 0 <;> cases c.sign <;> simp [even] <;> grind

private theorem unitTraceTarget_correct (w : BraidWord 5) :
    TwoPassTrace.normalize 2 w * (unitTraceTarget w : Rat) =
      (8 : Rat)^w.length * (4 : Rat)^6 * TwoPassTrace.loopValue 2 := by
  induction w with
  | nil => decide +kernel
  | cons c w ih =>
    rw [normalize_cons,List.length_cons,Rat.pow_succ]
    cases h : c.sign <;> simp only [unitTraceTarget, h, reduceCtorEq, ite_true, ite_false, Rat.intCast_mul] <;> grind

/-- The integer test is equivalent to exact normalized Jones evaluation
equal to one at bracket parameter two. -/
theorem integerTrace_eq_target_iff (w : BraidWord 5) :
    integerTrace w = unitTraceTarget w ↔
      SparseLaurent.evaluate 2 (ExactEvaluator.referencePolynomial ⟨5,w⟩) = 1 := by
  have scaled := traceTable_correct w model.identity
  have normalized := rationalTrace_correct model 2 (by decide) w
  have target := unitTraceTarget_correct w
  change (integerTrace w : Rat) = _ at scaled
  have power : 0 < (8 : Rat)^w.length := Rat.pow_pos (by decide)
  have loop : TwoPassTrace.loopValue 2 ≠ 0 := by decide +kernel
  have normalNonzero : TwoPassTrace.normalize 2 w ≠ 0 := by
    intro zero
    rw [zero,Rat.zero_mul] at target
    grind
  constructor
  · intro equality
    rw [equality] at scaled
    grind
  · intro evaluation
    rw [evaluation,Rat.mul_one] at normalized
    apply Rat.intCast_inj.mp
    grind

/-- Unit Jones coefficients pass the exact integer trace test. -/
theorem integerTrace_eq_target_of_unit (w : BraidWord 5)
    (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : integerTrace w = unitTraceTarget w := by
  have normalized := rationalTrace_of_unit model 2 (by decide) w unit
  have exactTrace := rationalTrace_correct model 2 (by decide) w
  have loop : TwoPassTrace.loopValue 2 ≠ 0 := by decide +kernel
  apply (integerTrace_eq_target_iff w).mpr
  grind

end Jones.TL₆
