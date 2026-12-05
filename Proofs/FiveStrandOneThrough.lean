import Proofs.FiveStrandBlockAction
import Proofs.ClosurePermutation

/-!
# Rescaling the five-strand one-through-strand block

The checked row action identifies the five-dimensional block with the
transfer trace. Its off-diagonal cap transitions exchange the two parts
of a bipartite graph. Diagonal rescaling then writes the generators in
the Burau parameter and its inverse.
-/

namespace Jones.TL₅

open BoundaryMatchingTransfer Lean.Grind

variable {K : Type} [CommRing K] [Inhabited K]

omit [CommRing K] in
private theorem readRow (f : Fin 5 → K) (j : Fin 5) : (Array.ofFn f)[j.val]! = f j := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

/-- The grading of the two parts of the loop-free cap transition graph. -/
def oneThroughGrade (p : Fin 5) : Nat := if p = 0 ∨ p = 3 then 0 else 1

private theorem grade_cases (p : Fin 5) : oneThroughGrade p = 0 ∨ oneThroughGrade p = 1 := by
  unfold oneThroughGrade
  split <;> simp

private theorem cap1_structure (i : Fin 4) (p : Fin 5) :
    ((oneThroughCapData i p).1 = 1 ∧ (oneThroughCapData i p).2 = p) ∨
      ((oneThroughCapData i p).1 = 0 ∧ oneThroughGrade (oneThroughCapData i p).2 ≠ oneThroughGrade p) := by
  rcases fin_four i with rfl | rfl | rfl | rfl <;>
    (have choices : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
     rcases choices with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

/-- Multiply a row by the rescaled generator at reciprocal Burau parameters. -/
def oneThroughLaurentRowAdvance (t ti : K) (u : Array K) (c : Crossing 4) : Array K :=
  Array.ofFn fun p : Fin 5 =>
    let (e, k) := oneThroughCapData c.index p
    if e = 1 then
      (match c.sign with
        | .positive => -t
        | .negative => -ti) * u[p.val]!
    else
      u[p.val]!+(match c.sign with
        | .positive => if oneThroughGrade p = 0 then 1 else t
        | .negative => if oneThroughGrade p = 0 then ti else 1) * u[k.val]!

/-- Multiply a row by the rescaled word action. -/
def oneThroughLaurentApplyRow (t ti : K) (u : Array K) (w : BraidWord 4) : Array K :=
  w.foldl (oneThroughLaurentRowAdvance t ti) u

private theorem rescaled_row_entry (q qi : K) (h : q*qi = 1) (c : Crossing 4)
    (u v : Array K) (related : ∀ p : Fin 5, v[p.val]! = qi^oneThroughGrade p*u[p.val]!)
    (p : Fin 5) :
    (oneThroughLaurentRowAdvance (qi^2) (q^2) v c)[p.val]! =
      qi^oneThroughGrade p*(block1RowAdvance (-q-qi) (generatorWeight q qi) u c)[p.val]! := by
  rw [oneThroughLaurentRowAdvance, readRow, block1RowAdvance_entry]
  simp only [related]
  rcases cap1_structure c.index p with ⟨loop, fixed⟩ | ⟨loop, opposite⟩
  · rw [loop, fixed, ite_eq_left rfl, Semiring.pow_one]
    cases c.sign <;> simp only [generatorWeight] <;> grind
  · rw [loop, ite_eq_right (by decide : (0 : Nat) ≠ 1), Semiring.pow_zero, Semiring.mul_one]
    rcases grade_cases p with low | high
    · have dest : oneThroughGrade (oneThroughCapData c.index p).2 = 1 := by
        rcases grade_cases (oneThroughCapData c.index p).2 with low' | high' <;> omega
      rw [low, dest, Semiring.pow_zero, Semiring.pow_one, Semiring.one_mul]
      cases c.sign <;>
        simp only [generatorWeight, Semiring.one_mul] <;> grind
    · have dest : oneThroughGrade (oneThroughCapData c.index p).2 = 0 := by
        rcases grade_cases (oneThroughCapData c.index p).2 with low' | high' <;> omega
      rw [high, dest, Semiring.pow_one, Semiring.pow_zero, Semiring.one_mul]
      cases c.sign <;>
        simp only [generatorWeight, ite_eq_right (by decide : (1 : Nat) ≠ 0),
          Semiring.one_mul] <;> grind

private theorem rescaled_word_row (q qi : K) (h : q*qi = 1) (w : BraidWord 4)
    (u v : Array K) (related : ∀ p : Fin 5, v[p.val]! = qi^oneThroughGrade p*u[p.val]!)
    (p : Fin 5) :
    (oneThroughLaurentApplyRow (qi^2) (q^2) v w)[p.val]! =
      qi^oneThroughGrade p*(block1ApplyRow (-q-qi) (generatorWeight q qi) u w)[p.val]! := by
  induction w generalizing u v with
  | nil => exact related p
  | cons c w ih =>
    exact ih _ _ (rescaled_row_entry q qi h c u v related)

private theorem laurentApplyRow_scale (t ti s : K) (w : BraidWord 4) (u v : Array K)
    (related : ∀ p : Fin 5, v[p.val]! = s*u[p.val]!) (p : Fin 5) :
    (oneThroughLaurentApplyRow t ti v w)[p.val]! = s*(oneThroughLaurentApplyRow t ti u w)[p.val]! := by
  induction w generalizing u v with
  | nil => exact related p
  | cons c w ih =>
    apply ih
    intro j
    simp only [oneThroughLaurentRowAdvance, readRow, related]
    split <;> grind

private def throughBasisRow (i : Fin 5) : Array K :=
  Array.ofFn fun p : Fin 5 => if p=i then 1 else 0

/-- The trace of the one-through-strand block in the reciprocal Burau parameters. -/
def oneThroughLaurentTrace (t ti : K) (w : BraidWord 4) : K :=
  ((List.finRange 5).map fun j =>
    (oneThroughLaurentApplyRow t ti (throughBasisRow j) w)[j.val]!).sum

private theorem diagonal_rescaled (q qi : K) (h : q*qi = 1) (w : BraidWord 4) (j : Fin 5) :
    ((block1WordMatrix (-q-qi) (generatorWeight q qi) w)[j.val]!)[j.val]! =
      (oneThroughLaurentApplyRow (qi^2) (q^2) (throughBasisRow j) w)[j.val]! := by
  rw [block1WordMatrix_basisRow]
  let u : Array K := throughBasisRow j
  let e := oneThroughGrade j
  let v : Array K := Array.ofFn fun k : Fin 5 => qi^e*u[k.val]!
  have related (k : Fin 5) : v[k.val]! = qi^oneThroughGrade k*u[k.val]! := by
    have lookup : v[k.val]! = qi^e*u[k.val]! := readRow _ _
    rw [lookup]
    by_cases hk : k=j
    · subst k; rfl
    · simp [u, throughBasisRow, hk, Semiring.mul_zero]
  have scaled := rescaled_word_row q qi h w u v related j
  have scale := laurentApplyRow_scale (qi^2) (q^2) (qi^e) w u v (fun k => readRow _ _) j
  rw [scale] at scaled
  have cancel : q^e*qi^e = 1 := by rw [← CommSemiring.mul_pow, h, Semiring.one_pow]
  have equality := congrArg (fun z : K => q^e*z) scaled
  rw [← Semiring.mul_assoc, ← Semiring.mul_assoc, cancel, Semiring.one_mul, Semiring.one_mul] at equality
  exact equality.symm

/-- The one-through-strand trace can use Laurent generators in the same
parameter as the four-dimensional Burau block. -/
theorem oneThrough_trace_eq_laurentTrace (q qi : K) (h : q*qi = 1) (w : BraidWord 4) :
    trace block1 5 (-q-qi) (generatorWeight q qi) model.identity w =
      oneThroughLaurentTrace (qi^2) (q^2) w := by
  rw [← block1WordMatrix_trace, oneThroughLaurentTrace]
  simp only [diagonal_rescaled q qi h w]

/-- At the bracket parameter a, both nontrivial traces in the five-strand
formula can use the parameter a^-4. -/
theorem fiveBlockTrace_eq_oneThroughLaurentTrace (a : Rat) (ha : a ≠ 0) (w : BraidWord 4) :
    fiveBlockTrace a w = oneThroughLaurentTrace (a^(-4 : Int)) (a^(4 : Int)) w := by
  have h : a^(2 : Int)*a^(-2 : Int) = 1 := by
    rw [← Rat.zpow_add ha, show (2 + -2 : Int) = 0 by decide, Rat.zpow_zero]
  have same := oneThrough_trace_eq_laurentTrace (a^(2 : Int)) (a^(-2 : Int)) h w
  have weight : generatorWeight (a^(2 : Int)) (a^(-2 : Int)) = cupWeight a := by
    funext s
    cases s <;> rfl
  have sq (k : Int) : (a^k)^2 = a^(k+k) := by rw [Rat.pow_succ, Rat.pow_one, Rat.zpow_add ha]
  rw [weight, show -(a^(2 : Int))-a^(-2 : Int) = loopValue a from rfl, sq, sq] at same
  exact same

private theorem writhe_mod_two (w : BraidWord 4) : writhe w % 2 = (w.length : Int) % 2 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change (c.sign.exponent+writhe w) % 2 = ((w.length+1 : Nat) : Int) % 2
    rw [Int.natCast_succ]
    cases c.sign <;> simp only [Sign.exponent] <;> omega

private theorem writhe_even_of_knot (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) :
    writhe w % 2 = 0 := by
  have length := ClosurePermutation.word_length_parity_of_isKnot ⟨4,w⟩ knot
  change w.length % 2 = 4 % 2 at length
  rw [writhe_mod_two]
  omega

private theorem rat_zpow_comp (a : Rat) (ha : a ≠ 0) (e n : Int) :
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

/-- The five-strand unit-Jones equation in the Burau parameter (t=A^{-4})
and its inverse, after cancelling the common loop factor. -/
theorem unitJones_oneThroughLaurentConstraint (a : Rat) (ha : a ≠ 0) (w : BraidWord 4)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    let t := a^(-4 : Int)
    let ti := a^(4 : Int)
    let s := t+ti
    s*s-1+s*standardBurauTrace4 t ti w+oneThroughLaurentTrace t ti w =
      t^(-(writhe w/2)) := by
  let t := a^(-4 : Int)
  let ti := a^(4 : Int)
  let s := t+ti
  let d := loopValue a
  let B := standardBurauTrace4 t ti w
  let C := oneThroughLaurentTrace t ti w
  let expression := s*s-1+s*B+C
  have even := writhe_even_of_knot w knot
  have p : parity w = 1 := by simp [parity, even]
  have base := unitJones_trace_constraint a ha w unit
  rw [p, Rat.intCast_one, Rat.one_mul, fiveBlockTrace_eq_oneThroughLaurentTrace a ha] at base
  change d = a^(-2*writhe w)*(U₅ d+U₃ d*B+U₁ d*C) at base
  have nonzero : d ≠ 0 := by
    intro zero
    have weight := burauWeight_ne_zero a ha
    change U₃ d ≠ 0 at weight
    rw [zero] at weight
    exact weight (by decide +kernel)
  have loopSquare : d*d = s+2 := by
    have inverse : a^(2 : Int)*a^(-2 : Int) = 1 := by
      rw [← Rat.zpow_add ha, show (2 + -2 : Int) = 0 by decide, Rat.zpow_zero]
    have plus : a^(2 : Int)*a^(2 : Int) = ti := by rw [← Rat.zpow_add ha]; rfl
    have minus : a^(-2 : Int)*a^(-2 : Int) = t := by rw [← Rat.zpow_add ha]; rfl
    change (-(a^(2 : Int))-a^(-2 : Int))*(-(a^(2 : Int))-a^(-2 : Int)) = t+ti+2
    grind
  have factored : U₅ d+U₃ d*B+U₁ d*C = d*expression := by
    dsimp only [U₅, U₃, U₁, expression]
    grind
  rw [factored] at base
  have inverse : a^(-2*writhe w)*a^(2*writhe w) = 1 := by
    rw [← Rat.zpow_add ha, show -2*writhe w+2*writhe w = 0 by omega, Rat.zpow_zero]
  have power : t^(-(writhe w/2)) = a^(2*writhe w) := by
    change (a^(-4 : Int))^(-(writhe w/2)) = _
    rw [rat_zpow_comp a ha, show (-4)*(-(writhe w/2)) = 2*writhe w by omega]
  have unscaled := congrArg (fun r : Rat => r*a^(2*writhe w)) base
  have cancel : d*(expression-t^(-(writhe w/2))) = 0 := by
    rw [power]
    grind
  have equal := (Field.of_mul_eq_zero cancel).resolve_left nonzero
  change expression = t^(-(writhe w/2))
  grind

end Jones.TL₅
