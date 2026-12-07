import Proofs.ThreeStrandBurauMinusOne
import Init.Data.Rat.Lemmas
import Init.Grind.FieldNormNum

/-!
# Three-strand detection from two Burau evaluations

It suffices to specialize the closed braid trace identity at `t = -1`
and `t = 4`. Small absolute trace gives three conjugacy families at the
first parameter. The second parameter rules out a nonzero central power.
-/

namespace Jones.BurauNormalForm

open ArtinWord (ofWord Cyclic generator)

private def wordWrithe (w : BraidWord n) : Int := (w.map fun c => c.sign.exponent).sum

private theorem wordWrithe_append (u v : BraidWord n) :
    wordWrithe (u ++ v) = wordWrithe u + wordWrithe v := by
  simp [wordWrithe, List.sum_append]

private theorem wordWrithe_step {u v : BraidWord n} (move : BraidStep u v) :
    wordWrithe u = wordWrithe v := by
  induction move with
  | cancel _ s => cases s <;> rfl
  | commute => rfl
  | braid => rfl
  | context _ _ _ ih => simp only [wordWrithe_append, ih]

private theorem wordWrithe_eq {u v : BraidWord n} (h : ArtinEq u v) :
    wordWrithe u = wordWrithe v := by
  induction h with
  | ofStep h => exact wordWrithe_step h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def writhe (w : ArtinWord n) : Int :=
  Quotient.liftOn w wordWrithe (fun _ _ h => wordWrithe_eq h)

theorem writhe_ofWord (w : BraidWord n) :
    writhe (ofWord w) = (w.map fun c => c.sign.exponent).sum := rfl

theorem writhe_mul (u v : ArtinWord n) : writhe (u * v) = writhe u + writhe v := by
  induction u, v using Quotient.inductionOn₂ with
  | h u v => exact wordWrithe_append u v

theorem writhe_cyclic {u v : ArtinWord n} (move : Cyclic u v) : writhe u = writhe v := by
  induction move with
  | refl => rfl
  | cycle u v => rw [writhe_mul, writhe_mul, Int.add_comm]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The rational specialization at `t = 4`. Its square root can be taken to
be `2`, so the writhe factor is an integral power of `-2`. -/
def atFour (w : ArtinWord 2) : Matrix Rat :=
  reducedBurau 4 (1 / 4) (by decide +kernel) w

def burauClosureAtFour (w : ArtinWord 2) : Rat :=
  (-2 : Rat) ^ writhe w * (17 / 4 + (atFour w).trace)

private theorem burauClosureAtFour_cyclic {u v : ArtinWord 2} (move : Cyclic u v) :
    burauClosureAtFour u = burauClosureAtFour v := by
  unfold burauClosureAtFour atFour
  rw [writhe_cyclic move, reducedBurau_trace_cyclic _ _ _ move]

/-- At `t = -1`, square the normalized trace expression to avoid
choosing a square root of `-1` in the coefficient ring. -/
def burauClosureSquareAtMinusOne (w : ArtinWord 2) : Int :=
  let sign : Int := if writhe w % 2 = 0 then 1 else -1
  let value := (atMinusOne w).trace - 2
  sign * (value * value)

private theorem small_of_closureSquare_eq_one (w : ArtinWord 2)
    (value : burauClosureSquareAtMinusOne w = 1) :
    absoluteTrace w = 1 ∨ absoluteTrace w = 3 := by
  unfold burauClosureSquareAtMinusOne at value
  split at value
  · have hs : ((atMinusOne w).trace - 3) * ((atMinusOne w).trace - 1) = 0 := by grind
    rcases Int.mul_eq_zero.mp hs with h | h <;> unfold absoluteTrace <;> omega
  · simp only [Int.neg_mul, Int.one_mul] at value
    have hs := Int.sq_nonneg ((atMinusOne w).trace - 2)
    rw [Int.pow_succ, Int.pow_one] at hs
    exfalso
    omega

private abbrev GroupWord := ArtinWord 2

private theorem atFour_mul (u v : GroupWord) : atFour (u * v) = atFour u * atFour v :=
  reducedBurau_mul _ _ _ u v

private theorem fullTwist_values (d : Int) :
    (-2 : Rat) ^ writhe (fullTwists d) = 64 ^ d ∧
      atFour (fullTwists d) = Matrix.scalar (64 ^ d) := by
  have posWrithe : writhe h = 6 := rfl
  have negWrithe : writhe h⁻¹ = -6 := rfl
  have posMatrix : atFour h = Matrix.scalar 64 := by decide +kernel
  have negMatrix : atFour h⁻¹ = Matrix.scalar (1 / 64) := by decide +kernel
  have posPower : (-2 : Rat) ^ (6 : Int) = 64 ^ (1 : Int) := by decide +kernel
  have negPower : (-2 : Rat) ^ (-6 : Int) = 64 ^ (-1 : Int) := by decide +kernel
  have negScalar : (1 / 64 : Rat) = 64 ^ (-1 : Int) := by decide +kernel
  cases d with
  | ofNat k =>
    induction k with
    | zero => exact ⟨by decide +kernel, by decide +kernel⟩
    | succ k ih =>
      rw [show Int.ofNat (k + 1) = Int.ofNat k + 1 by rfl, fullTwists_add_one]
      constructor
      · rw [writhe_mul, posWrithe, Rat.zpow_add (by decide +kernel : (-2 : Rat) ≠ 0),
          ih.1, posPower, ← Rat.zpow_add (by decide +kernel : (64 : Rat) ≠ 0)]
      · rw [atFour_mul, ih.2, posMatrix, Matrix.scalar_mul,
          Rat.zpow_add_one (by decide +kernel : (64 : Rat) ≠ 0)]
  | negSucc k =>
    induction k with
    | zero => exact ⟨by decide +kernel, by decide +kernel⟩
    | succ k ih =>
      have step : Int.negSucc k + (-1) = Int.negSucc k - 1 := by omega
      rw [show Int.negSucc (k + 1) = Int.negSucc k - 1 by omega, fullTwists_sub_one]
      constructor
      · rw [writhe_mul, negWrithe, Rat.zpow_add (by decide +kernel : (-2 : Rat) ≠ 0),
          ih.1, negPower, ← Rat.zpow_add (by decide +kernel : (64 : Rat) ≠ 0), step]
      · rw [atFour_mul, ih.2, negMatrix, negScalar, Matrix.scalar_mul,
          ← Rat.zpow_add (by decide +kernel : (64 : Rat) ≠ 0), step]

/-- The reduced Burau matrix of a three-strand full twist power at
parameter four is scalar. -/
theorem atFour_fullTwists (d : Int) : atFour (fullTwists d) = Matrix.scalar (64^d) :=
  (fullTwist_values d).2

/-- The braid writhe of a full twist power on three strands. -/
theorem writhe_fullTwists (d : Int) : writhe (fullTwists d) = 6*d := by
  cases d with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show Int.ofNat (k+1) = Int.ofNat k+1 by rfl,fullTwists_add_one,writhe_mul,ih]
      change 6*Int.ofNat k+6 = 6*(Int.ofNat k+1)
      omega
  | negSucc k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show Int.negSucc (k+1) = Int.negSucc k-1 by omega,fullTwists_sub_one,writhe_mul,ih]
      change 6*Int.negSucc k+(-6) = 6*(Int.negSucc k-1)
      omega

private theorem burauClosureAtFour_withTwists (d : Int) (w : GroupWord) :
    burauClosureAtFour (fullTwists d * w) =
      (64 : Rat) ^ d * (-2 : Rat) ^ writhe w * (17 / 4 + (64 : Rat) ^ d * (atFour w).trace) := by
  obtain ⟨hw, hm⟩ := fullTwist_values d
  unfold burauClosureAtFour
  rw [writhe_mul, Rat.zpow_add (by decide +kernel : (-2 : Rat) ≠ 0), hw, atFour_mul, hm, Matrix.trace_scalar_mul]

private theorem pow64_strict (x : Int) : (64 : Rat) ^ x < (64 : Rat) ^ (x + 1) := by
  rw [Rat.zpow_add_one (by decide +kernel : (64 : Rat) ≠ 0)]
  have step := Rat.mul_lt_mul_of_pos_left (a := 1) (b := 64) (c := (64 : Rat) ^ x)
    (by decide +kernel) (Rat.zpow_pos (by decide +kernel))
  rwa [Rat.mul_one] at step

private theorem pow64_mono (x y : Int) (hxy : x ≤ y) : (64 : Rat) ^ x ≤ (64 : Rat) ^ y := by
  have aux (n : Nat) : (64 : Rat) ^ x ≤ (64 : Rat) ^ (x + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show x + ((n + 1 : Nat) : Int) = (x + (n : Int)) + 1 by omega]
      exact Rat.le_trans ih (Rat.le_of_lt (pow64_strict _))
  have eq : x + ((y - x).toNat : Int) = y := by omega
  simpa only [eq] using aux (y - x).toNat

/-- At parameter four the three-strand full twist eigenvalue grows
strictly with its integral exponent. -/
theorem pow64_lt_of_lt {x y : Int} (less : x < y) : (64 : Rat)^x < (64 : Rat)^y := by
  have strict := pow64_strict x
  have mono := pow64_mono (x+1) y (by omega)
  grind only

private theorem eq_zero_of_between (d : Int) (lo : (1 / 64 : Rat) < (64 : Rat) ^ d)
    (hi : (64 : Rat) ^ d < 64) : d = 0 := by
  have low : (64 : Rat) ^ (-1 : Int) = 1 / 64 := by decide +kernel
  have high : (64 : Rat) ^ (1 : Int) = 64 := by decide +kernel
  by_cases hn : d < 0
  · have bad := pow64_mono d (-1) (by omega)
    rw [low] at bad
    exfalso
    grind
  · by_cases hp : 0 < d
    · have bad := pow64_mono 1 d (by omega)
      rw [high] at bad
      exfalso
      grind
    · omega

private theorem r_center_eq_zero (d : Int) (unit : burauClosureAtFour (fullTwists d * r) = 1) :
    d = 0 := by
  rw [burauClosureAtFour_withTwists] at unit
  have w : (-2 : Rat) ^ writhe r = 4 := by decide +kernel
  have tr : (atFour r).trace = -4 := by decide +kernel
  rw [w, tr] at unit
  let x := (64 : Rat) ^ d
  change x * 4 * (17 / 4 + x * -4) = 1 at unit
  have factor : (x - 1) * (x - 1 / 16) = 0 := by grind
  have roots : x = 1 ∨ x = 1 / 16 := by grind
  apply eq_zero_of_between
  · change 1 / 64 < x
    rcases roots with roots | roots <;> rw [roots] <;> decide +kernel
  · change x < 64
    rcases roots with roots | roots <;> rw [roots] <;> decide +kernel

private theorem rInv_center_eq_zero (d : Int)
    (unit : burauClosureAtFour (fullTwists d * r⁻¹) = 1) : d = 0 := by
  rw [burauClosureAtFour_withTwists] at unit
  have w : (-2 : Rat) ^ writhe r⁻¹ = 1 / 4 := by decide +kernel
  have tr : (atFour r⁻¹).trace = -(1 / 4) := by decide +kernel
  rw [w, tr] at unit
  let x := (64 : Rat) ^ d
  change x * (1 / 4) * (17 / 4 + x * -(1 / 4)) = 1 at unit
  have factor : (x - 1) * (x - 16) = 0 := by grind
  have roots : x = 1 ∨ x = 16 := by grind
  apply eq_zero_of_between
  · change 1 / 64 < x
    rcases roots with roots | roots <;> rw [roots] <;> decide +kernel
  · change x < 64
    rcases roots with roots | roots <;> rw [roots] <;> decide +kernel

private theorem mixed_center_eq_zero (d : Int)
    (unit : burauClosureAtFour (fullTwists d * (first * second⁻¹)) = 1) : d = 0 := by
  rw [burauClosureAtFour_withTwists] at unit
  have w : (-2 : Rat) ^ writhe (first * second⁻¹) = 1 := by decide +kernel
  have tr : (atFour (first * second⁻¹)).trace = -(13 / 4) := by decide +kernel
  rw [w, tr] at unit
  let x := (64 : Rat) ^ d
  change x * 1 * (17 / 4 + x * -(13 / 4)) = 1 at unit
  have factor : (x - 1) * (x - 4 / 13) = 0 := by grind
  have roots : x = 1 ∨ x = 4 / 13 := by grind
  apply eq_zero_of_between
  · change 1 / 64 < x
    rcases roots with roots | roots <;> rw [roots] <;> decide +kernel
  · change x < 64
    rcases roots with roots | roots <;> rw [roots] <;> decide +kernel

private theorem adjacent_pair_unknot (a b : Sign) :
    IsUnknot ⟨2, [⟨0, a⟩, ⟨1, b⟩]⟩ := by
  let mid : BraidWord 1 := [⟨0, a⟩]
  have first : MarkovEquivalent unknot ⟨1, mid⟩ := .step (.stabilize [] a)
  have last : MarkovEquivalent ⟨1, mid⟩ ⟨2, [⟨0, a⟩, ⟨1, b⟩]⟩ := .step (.stabilize mid b)
  exact (first.trans last).symm

/-- A three-strand braid is Markov-trivial if the squared trace expression at
`t = -1` and the trace expression at `t = 4` are both one. The two
specializations of the Jones trace formula would give these hypotheses. -/
theorem detects_of_specialized_Burau (w : BraidWord 2)
    (atRoot : burauClosureSquareAtMinusOne (ofWord w) = 1)
    (atPositive : burauClosureAtFour (ofWord w) = 1) : IsUnknot ⟨2, w⟩ := by
  obtain ⟨d, standard | standard | standard⟩ := exists_small_trace_form w (small_of_closureSquare_eq_one _ atRoot)
  · have unit := (burauClosureAtFour_cyclic standard).symm.trans atPositive
    have dZero := r_center_eq_zero d unit
    subst d
    simp only [fullTwists_zero, ArtinWord.one_mul] at standard
    exact .trans (standard.markov rfl rfl) (adjacent_pair_unknot .positive .positive)
  · have unit := (burauClosureAtFour_cyclic standard).symm.trans atPositive
    have dZero := rInv_center_eq_zero d unit
    subst d
    simp only [fullTwists_zero, ArtinWord.one_mul] at standard
    have swap : Cyclic r⁻¹
        (generator (0 : Fin 2) .negative * generator (1 : Fin 2) .negative) := by
      rw [r, ArtinWord.inv_mul_rev, first, second, ArtinWord.generator_inv, ArtinWord.generator_inv]
      exact .cycle _ _
    exact .trans ((standard.trans swap).markov rfl rfl) (adjacent_pair_unknot .negative .negative)
  · have unit := (burauClosureAtFour_cyclic standard).symm.trans atPositive
    have dZero := mixed_center_eq_zero d unit
    subst d
    simp only [fullTwists_zero, ArtinWord.one_mul] at standard
    exact .trans (standard.markov rfl rfl) (adjacent_pair_unknot .positive .negative)

end Jones.BurauNormalForm
