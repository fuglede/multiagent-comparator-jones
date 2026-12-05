import Proofs.SevenStrandTracePruning
import Proofs.SparseLaurentSeparation

/-!
# Exact unit Jones coefficients of the eight selected profiles
-/

namespace Jones.AdjacentProjection

open TwoPassTrace SparseLaurent ExactEvaluator

private def middleProfile (s a b c d : Sign) : Prop :=
  (a = s.flip ∧ b = s ∧ c = s ∧ d = s) ∨ (a = s ∧ b = s.flip ∧ c = s ∧ d = s) ∨
  (a = s ∧ b = s ∧ c = s.flip ∧ d = s) ∨ (a = s ∧ b = s ∧ c = s ∧ d = s.flip)

private def binaryWeight (x y : Rat) : Sign → Bool → Rat
  | .positive, false => x
  | .positive, true => y
  | .negative, false => y
  | .negative, true => x

private def value (x y : Rat) (s a b c d : Sign) : Rat :=
  (trace (-(x*x) - y*y) 6 (fun i => binaryWeight x y (passProfile s s a b i))
    (fun i => binaryWeight x y (passProfile s s c d i))).1

set_option maxHeartbeats 800000 in
private theorem raw_value (x y : Rat) (inv : x * y = 1) (s a b c d : Sign)
    (middle : middleProfile s a b c d) :
    value x y s a b c d = (binaryWeight x y s false)^(6 : Nat) := by
  rcases middle with h | h | h | h
  all_goals
    obtain ⟨ha,hb,hc,hd⟩ := h
    subst a b c d
    cases s <;> simp [value,trace,innerFactor,lowerBits,binaryWeight,passProfile,Sign.flip,Fin.castSucc,Fin.last] <;> grind

private theorem candidate_writhe (s a b c d : Sign) (middle : middleProfile s a b c d) :
    Khovanov.writhe (sevenStrandProfile s s a b c d).word = 2*s.exponent := by
  rcases middle with h | h | h | h
  all_goals
    obtain ⟨ha,hb,hc,hd⟩ := h
    subst a b c d
    cases s <;> decide +kernel

private theorem weight_binary (t : Rat) (s : Sign) (flag : Bool) :
    smoothingWeight t s flag = binaryWeight t t⁻¹ s flag := by
  cases s <;> cases flag <;> simp [smoothingWeight,binaryWeight,Sign.exponent,Rat.zpow_neg]

private theorem loop_binary (t : Rat) (nonzero : t ≠ 0) : loopValue t = -(t*t) - t⁻¹*t⁻¹ := by
  have invSquare : t ^ (-2 : Int) = t⁻¹*t⁻¹ := by
    rw [show (-2 : Int) = -1 + -1 by decide,Rat.zpow_add nonzero,Rat.zpow_neg,Rat.zpow_one]
  rw [loopValue,invSquare,show (2 : Int) = (2 : Nat) from rfl,Rat.zpow_natCast,Rat.pow_succ,Rat.pow_one]

private theorem zpow_pow (t : Rat) (nonzero : t ≠ 0) (k : Int) (n : Nat) :
    (t^k)^n = t^(k*(n : Int)) := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ,ih,← Rat.zpow_add nonzero]
    have castSucc : ((n+1 : Nat) : Int) = (n : Int)+1 := by omega
    rw [castSucc,Int.mul_add,Int.mul_one]

/-- Every residual profile has normalized evaluation one at every
nonzero rational parameter. -/
private theorem candidate_value (t : Rat) (nonzero : t ≠ 0) (s a b c d : Sign)
    (middle : middleProfile s a b c d) :
    evaluateTwoPass t (passProfile s s a b) (passProfile s s c d) = 1 := by
  have raw := raw_value t t⁻¹ (Rat.mul_inv_cancel _ nonzero) s a b c d middle
  have w := candidate_writhe s a b c d middle
  change Khovanov.writhe (ascending (passProfile s s a b) ++ ascending (passProfile s s c d)) =
    2*s.exponent at w
  have parity : Khovanov.paritySign (2*s.exponent) = 1 := by cases s <;> decide +kernel
  have weights (q : Sign) : smoothingWeight t q = binaryWeight t t⁻¹ q := funext (weight_binary t q)
  simp only [evaluateTwoPass,normalize,w,parity,Rat.intCast_one,Rat.one_mul,weights,loop_binary t nonzero]
  change t^(-3*(2*s.exponent)) * value t t⁻¹ s a b c d = 1
  rw [raw,← weight_binary t s false]
  change t^(-3*(2*s.exponent)) * (t^s.exponent)^(6 : Nat) = 1
  rw [zpow_pow t nonzero,← Rat.zpow_add nonzero]
  change t^(-3*(2*s.exponent) + s.exponent*6) = 1
  rw [show -3*(2*s.exponent) + s.exponent*6 = 0 by omega,Rat.zpow_zero]

private theorem candidate_word_unit (s a b c d : Sign) (middle : middleProfile s a b c d) :
    jonesCoefficient (sevenStrandProfile s s a b c d) = oneCoefficient := by
  have exactCoefficients := coefficient_eq_of_evaluations
    (referencePolynomial (sevenStrandProfile s s a b c d)) [(0,1)] (by
      intro t nonzero
      have valueOne := (evaluateTwoPass_correct t nonzero (passProfile s s a b)
        (passProfile s s c d)).symm.trans (candidate_value t nonzero s a b c d middle)
      change evaluate t (referencePolynomial (sevenStrandProfile s s a b c d)) = 1 at valueOne
      rw [valueOne]
      simp [evaluate,Rat.add_zero,Rat.mul_one])
  funext e
  rw [← referencePolynomial_correct,congrFun exactCoefficients e]
  simp [coefficient,oneCoefficient]

private theorem all_profiles_knot (l r a b c d : Sign) :
    IsKnot (sevenStrandProfile l r a b c d) := by
  change componentCount ((sevenStrandProfile l r a b c d).word.map
    (fun c => (c.index,.crossed))) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount]
  change ClosurePermutation.cycleCount
    (List.finRange 6 ++ List.finRange 6) = 1
  decide +kernel

/-- All eight residual words are knots and have exact unit Jones
coefficients. Their Markov classes are the remaining question. -/
theorem candidate_words_unit (w : BraidWord 6) (member : w ∈ sevenStrandCandidateWords) :
    IsKnot ⟨6,w⟩ ∧ jonesCoefficient ⟨6,w⟩ = oneCoefficient := by
  have oneSide (s : Sign) (inside : w ∈ bothOuter s) :
      IsKnot ⟨6,w⟩ ∧ jonesCoefficient ⟨6,w⟩ = oneCoefficient := by
    simp only [bothOuter,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · exact ⟨all_profiles_knot ..,candidate_word_unit s s.flip s s s (.inl ⟨rfl,rfl,rfl,rfl⟩)⟩
    · exact ⟨all_profiles_knot ..,candidate_word_unit s s s.flip s s (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩))⟩
    · exact ⟨all_profiles_knot ..,candidate_word_unit s s s s.flip s (.inr (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩)))⟩
    · exact ⟨all_profiles_knot ..,candidate_word_unit s s s s s.flip (.inr (.inr (.inr ⟨rfl,rfl,rfl,rfl⟩)))⟩
  rcases List.mem_append.mp member with hp | hn
  · exact oneSide .positive hp
  · exact oneSide .negative hn

end Jones.AdjacentProjection
