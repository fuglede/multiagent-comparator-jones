import Proofs.ThreeStrandNormalForm
import Proofs.ThreeStrandBurauRepresentation

/-!
# Small three-strand Burau traces at `t = -1`

The two paired blocks of the cyclic normal form specialize, up to sign,
to the upper and lower elementary shears. The trace of a product of the
unsigned shears is at least two plus the product of their multiplicities.
-/

namespace Jones.BurauNormalForm

open ArtinWord (ofWord Cyclic)

namespace Matrix

/-- An upper shear for `true`, a lower shear for `false`. -/
def shear : Bool → Matrix Int
  | true => ⟨1, 1, 0, 1⟩
  | false => ⟨1, 0, 1, 1⟩

def shears : List Bool → Matrix Int
  | [] => 1
  | b :: bs => shear b * shears bs

private def upperCount : List Bool → Int
  | [] => 0
  | true :: bs => upperCount bs + 1
  | false :: bs => upperCount bs

private def lowerCount : List Bool → Int
  | [] => 0
  | true :: bs => lowerCount bs
  | false :: bs => lowerCount bs + 1

private theorem counts_nonneg (steps : List Bool) :
    0 ≤ upperCount steps ∧ 0 ≤ lowerCount steps := by
  induction steps with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [upperCount, lowerCount] <;> omega

private theorem count_sum (steps : List Bool) :
    upperCount steps + lowerCount steps = (steps.length : Int) := by
  induction steps with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [upperCount, lowerCount, List.length_cons, Int.natCast_succ] <;> omega

private structure Bounds (steps : List Bool) : Prop where
  diag₁ : 1 ≤ (shears steps).a
  diag₂ : 1 ≤ (shears steps).d
  upper : upperCount steps ≤ (shears steps).b
  lower : lowerCount steps ≤ (shears steps).c
  traceGe : 2 + upperCount steps * lowerCount steps ≤ trace (shears steps)

private theorem shear_bounds (steps : List Bool) : Bounds steps := by
  induction steps with
  | nil => exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  | cons b bs ih =>
    have ⟨hU, hL⟩ := counts_nonneg bs
    obtain ⟨ha, hd, hb, hc, htr⟩ := ih
    cases b
    · constructor <;> simp only [shears, shear, mul_eq, product, trace, upperCount, lowerCount,
        Int.one_mul, Int.zero_mul, Int.add_zero, Int.mul_add, Int.mul_one]
      all_goals unfold trace at htr; omega
    · constructor <;> simp only [shears, shear, mul_eq, product, trace, upperCount, lowerCount,
        Int.one_mul, Int.zero_mul, Int.zero_add, Int.add_mul]
      all_goals unfold trace at htr; omega

private theorem shear_trace_if_zero_upper (steps : List Bool) (hz : upperCount steps = 0) :
    (shears steps).b = 0 ∧ trace (shears steps) = 2 := by
  induction steps with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases b
    · obtain ⟨hb, ht⟩ := ih hz
      simp only [shears, shear, mul_eq, product, trace, Int.one_mul, Int.zero_mul, Int.add_zero]
      unfold trace at ht
      omega
    · have h := (counts_nonneg bs).1
      simp only [upperCount] at hz
      omega

private theorem shear_trace_if_zero_lower (steps : List Bool) (hz : lowerCount steps = 0) :
    (shears steps).c = 0 ∧ trace (shears steps) = 2 := by
  induction steps with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases b
    · have h := (counts_nonneg bs).2
      simp only [lowerCount] at hz
      omega
    · obtain ⟨hc, ht⟩ := ih hz
      simp only [shears, shear, mul_eq, product, trace, Int.one_mul, Int.zero_mul,
        Int.zero_add]
      unfold trace at ht
      omega

/-- A shear product with absolute trace one or three contains precisely
one upper and one lower shear. -/
theorem shears_small_trace (steps : List Bool)
    (small : (trace (shears steps)).natAbs = 1 ∨ (trace (shears steps)).natAbs = 3) :
    steps = [true, false] ∨ steps = [false, true] := by
  have bounds := shear_bounds steps
  have ⟨hU, hL⟩ := counts_nonneg steps
  have htrace : 0 ≤ trace (shears steps) := by
    unfold trace
    have := bounds.diag₁
    have := bounds.diag₂
    omega
  have heq : trace (shears steps) = 1 ∨ trace (shears steps) = 3 := by omega
  have hU₀ : upperCount steps ≠ 0 := by
    intro hz
    rw [(shear_trace_if_zero_upper steps hz).2] at heq
    omega
  have hL₀ : lowerCount steps ≠ 0 := by
    intro hz
    rw [(shear_trace_if_zero_lower steps hz).2] at heq
    omega
  have leOne : upperCount steps * lowerCount steps ≤ 1 := by
    have := bounds.traceGe
    omega
  have exactU : upperCount steps = 1 := by
    have lo : upperCount steps * 1 ≤ upperCount steps * lowerCount steps :=
      Int.mul_le_mul_of_nonneg_left (by omega) hU
    omega
  have exactL : lowerCount steps = 1 := by
    rw [exactU, Int.one_mul] at leOne
    omega
  have length : steps.length = 2 := by
    have hs := count_sum steps
    omega
  cases steps with
  | nil => contradiction
  | cons a steps =>
    cases steps with
    | nil => simp at length
    | cons b tail =>
      have htail : tail = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at length
        omega)
      subst tail
      cases a <;> cases b <;> simp [upperCount] at exactU ⊢

private theorem replicate_of_upper_zero (steps : List Bool) (zero : upperCount steps = 0) :
    steps = List.replicate steps.length false := by
  induction steps with
  | nil => rfl
  | cons b steps ih =>
    cases b
    · have h := ih (by exact zero)
      exact congrArg (List.cons false) h
    · have nonneg := (counts_nonneg steps).1
      change upperCount steps+1 = 0 at zero
      omega

private theorem replicate_of_lower_zero (steps : List Bool) (zero : lowerCount steps = 0) :
    steps = List.replicate steps.length true := by
  induction steps with
  | nil => rfl
  | cons b steps ih =>
    cases b
    · have nonneg := (counts_nonneg steps).2
      change lowerCount steps+1 = 0 at zero
      omega
    · have h := ih (by exact zero)
      exact congrArg (List.cons true) h

/-- A nonnegative shear product of trace two uses only one shear direction. -/
theorem shears_trace_two (steps : List Bool) (parabolic : (trace (shears steps)).natAbs = 2) :
    ∃ b : Bool, steps = List.replicate steps.length b := by
  have b := shear_bounds steps
  have ⟨hU,hL⟩ := counts_nonneg steps
  have upper := b.traceGe
  have nonneg : 0 ≤ upperCount steps*lowerCount steps := Int.mul_nonneg hU hL
  have product : upperCount steps*lowerCount steps = 0 := by omega
  rcases Int.mul_eq_zero.mp product with zero | zero
  · exact ⟨false,replicate_of_upper_zero steps zero⟩
  · exact ⟨true,replicate_of_lower_zero steps zero⟩

end Matrix

/-- The reduced Burau representation specialized at `t = -1`. -/
def atMinusOne (w : ArtinWord 2) : Matrix Int :=
  reducedBurau (-1) (-1) (by decide) w

@[simp] theorem atMinusOne_one : atMinusOne 1 = 1 := rfl

theorem atMinusOne_mul (u v : ArtinWord 2) : atMinusOne (u * v) = atMinusOne u * atMinusOne v :=
  reducedBurau_mul _ _ _ u v

private theorem atMinusOne_h : atMinusOne h = -1 := rfl
private theorem atMinusOne_hInv : atMinusOne h⁻¹ = -1 := rfl

private theorem atMinusOne_fullTwists (d : Int) :
    atMinusOne (fullTwists d) = 1 ∨ atMinusOne (fullTwists d) = -1 := by
  cases d with
  | ofNat k =>
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      rw [show (Int.ofNat (k + 1)) = Int.ofNat k + 1 by rfl, fullTwists_add_one,
        atMinusOne_mul, atMinusOne_h]
      rcases ih with ih | ih
      · right
        rw [ih]
        simp
      · left
        rw [ih]
        simp
  | negSucc k =>
    induction k with
    | zero => exact .inr rfl
    | succ k ih =>
      rw [show Int.negSucc (k + 1) = Int.negSucc k - 1 by omega, fullTwists_sub_one,
        atMinusOne_mul, atMinusOne_hInv]
      rcases ih with ih | ih
      · right
        rw [ih]
        simp
      · left
        rw [ih]
        simp

def absoluteTrace (w : ArtinWord 2) : Nat := (Matrix.trace (atMinusOne w)).natAbs

theorem absoluteTrace_cyclic {u v : ArtinWord 2} (move : Cyclic u v) :
    absoluteTrace u = absoluteTrace v := by
  induction move with
  | refl => rfl
  | cycle u v => simp only [absoluteTrace, atMinusOne_mul, Matrix.trace_comm (atMinusOne u)]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem absoluteTrace_fullTwists (d : Int) (w : ArtinWord 2) :
    absoluteTrace (fullTwists d * w) = absoluteTrace w := by
  unfold absoluteTrace
  rw [atMinusOne_mul]
  rcases atMinusOne_fullTwists d with h | h <;> simp [h]

private theorem atMinusOne_blocks (steps : List Bool) :
    atMinusOne (evaluate (blocks steps)) = Matrix.shears steps ∨
      atMinusOne (evaluate (blocks steps)) = -Matrix.shears steps := by
  induction steps with
  | nil => exact .inl rfl
  | cons b bs ih =>
    have trueBlock : atMinusOne r⁻¹ * atMinusOne s = Matrix.shear true := rfl
    have falseBlock : atMinusOne r * atMinusOne s = -Matrix.shear false := rfl
    cases b
    · simp only [blocks, evaluate, Factor.value, Bool.false_eq_true, ite_false, atMinusOne_mul,
        ← Matrix.mul_assoc (atMinusOne r), falseBlock, Matrix.shears]
      rcases ih with ih | ih
      · exact .inr (by simp [ih])
      · exact .inl (by simp [ih])
    · simp only [blocks, evaluate, Factor.value, ite_true, atMinusOne_mul,
        ← Matrix.mul_assoc (atMinusOne r⁻¹), trueBlock, Matrix.shears]
      rcases ih with ih | ih
      · exact .inl (by simp [ih])
      · exact .inr (by simp [ih])

private theorem absoluteTrace_blocks (steps : List Bool) :
    absoluteTrace (evaluate (blocks steps)) = (Matrix.trace (Matrix.shears steps)).natAbs := by
  rcases atMinusOne_blocks steps with h | h <;> simp [absoluteTrace, h]

/-- Every three-strand braid with absolute Burau trace one or three at
`t = -1` is cyclically Artin-equivalent to a central power times one
of the positive, negative, or mixed-sign two-crossing pairs. -/
theorem exists_small_trace_form (w : BraidWord 2)
    (small : absoluteTrace (ofWord w) = 1 ∨ absoluteTrace (ofWord w) = 3) :
    ∃ d : Int,
      Cyclic (ofWord w) (fullTwists d * r) ∨
      Cyclic (ofWord w) (fullTwists d * r⁻¹) ∨
      Cyclic (ofWord w) (fullTwists d * (first * second⁻¹)) := by
  obtain ⟨d, shape, move⟩ := exists_cyclic_form w
  rw [absoluteTrace_cyclic move, absoluteTrace_fullTwists] at small
  cases shape with
  | empty =>
    have eq : absoluteTrace (evaluate Shape.empty.factors) = 2 := rfl
    rw [eq] at small
    omega
  | single a =>
    cases a with
    | orderTwo =>
      have eq : absoluteTrace (evaluate (Shape.single .orderTwo).factors) = 0 := rfl
      rw [eq] at small
      omega
    | orderThree =>
      refine ⟨d, .inl ?_⟩
      simpa only [Shape.factors, evaluate, Factor.value, ArtinWord.mul_one] using move
    | orderThreeInv =>
      refine ⟨d, .inr (.inl ?_)⟩
      simpa only [Shape.factors, evaluate, Factor.value, ArtinWord.mul_one] using move
  | paired steps =>
    rw [Shape.factors, absoluteTrace_blocks] at small
    change Cyclic (ofWord w) (fullTwists d * evaluate (blocks steps)) at move
    rcases Matrix.shears_small_trace steps small with eq | eq
    · subst steps
      exact ⟨d + 1, .inr (.inr (move.trans (mixed_blocks_form d true false (by decide))))⟩
    · subst steps
      exact ⟨d + 1, .inr (.inr (move.trans (mixed_blocks_form d false true (by decide))))⟩

/-- A three-strand word of absolute Burau trace two at minus one
can be cycled to a central power times blocks of a single shear direction. -/
theorem exists_trace_two_uniform_blocks (w : BraidWord 2) (parabolic : absoluteTrace (ofWord w) = 2) :
    ∃ (d : Int) (b : Bool) (k : Nat),
      Cyclic (ofWord w) (fullTwists d * evaluate (blocks (List.replicate k b))) := by
  obtain ⟨d,shape,move⟩ := exists_cyclic_form w
  rw [absoluteTrace_cyclic move,absoluteTrace_fullTwists] at parabolic
  cases shape with
  | empty => exact ⟨d,true,0,move⟩
  | single a =>
    cases a with
    | orderTwo =>
      have eq : absoluteTrace (evaluate (Shape.single .orderTwo).factors) = 0 := rfl
      rw [eq] at parabolic
      omega
    | orderThree =>
      have eq : absoluteTrace (evaluate (Shape.single .orderThree).factors) = 1 := rfl
      rw [eq] at parabolic
      omega
    | orderThreeInv =>
      have eq : absoluteTrace (evaluate (Shape.single .orderThreeInv).factors) = 1 := rfl
      rw [eq] at parabolic
      omega
  | paired steps =>
    rw [Shape.factors,absoluteTrace_blocks] at parabolic
    obtain ⟨b,uniform⟩ := Matrix.shears_trace_two steps parabolic
    refine ⟨d,b,steps.length,?_⟩
    change Cyclic (ofWord w) (fullTwists d * evaluate (blocks steps)) at move
    exact congrArg (fun bits => fullTwists d * evaluate (blocks bits)) uniform ▸ move

/-- A three-strand word of absolute Burau trace two at minus one
is cyclically equivalent to a full twist power times a power of one
generator. -/
theorem exists_trace_two_generator_form (w : BraidWord 2) (parabolic : absoluteTrace (ofWord w) = 2) :
    ∃ (d : Int) (c : Crossing 2) (k : Nat),
      Cyclic (ofWord w) (fullTwists d * ofWord (List.replicate k c)) := by
  obtain ⟨d,b,k,move⟩ := exists_trace_two_uniform_blocks w parabolic
  cases b
  · rw [fullTwists_uniform_lower_blocks] at move
    exact ⟨d+(k : Int),⟨1,.negative⟩,k,move⟩
  · rw [evaluate_uniform_upper_blocks] at move
    exact ⟨d,⟨0,.positive⟩,k,move⟩

end Jones.BurauNormalForm
