import Proofs.FiveStrandBurau
import Proofs.ArtinWord
import Proofs.ClosurePermutation
import Proofs.MatchingJonesEvaluation

/-!
# Bigelow's five-strand Burau kernel word

The two conjugated twists are from Bigelow, *The Burau representation is
not faithful for n = 5*, Geometry & Topology 3 (1999), p. 403.
-/

namespace Jones.TL₅

open SparseLaurent BoundaryMatchingTransfer Lean.Grind

private def artin (letters : List Int) : BraidWord 4 :=
  letters.map fun k => ⟨Fin.ofNat 4 (k.natAbs-1), if k < 0 then .negative else .positive⟩

private def psiOne : BraidWord 4 := artin [-3,2,1,1,2,4,4,4,3,2]
private def psiTwo : BraidWord 4 := artin [-4,3,2,-1,-1,2,1,1,2,2,1,4,4,4,4,4]

private def halfTwist : BraidWord 4 := ArtinWord.inverseWord psiOne ++ artin [4] ++ psiOne
private def boundaryTwist : BraidWord 4 :=
  ArtinWord.inverseWord psiTwo ++ artin [4,3,2,1,1,2,3,4] ++ psiTwo

/-- The commutator of Bigelow's two conjugated twists. -/
def bigelowWord : BraidWord 4 :=
  halfTwist ++ boundaryTwist ++ ArtinWord.inverseWord halfTwist ++ ArtinWord.inverseWord boundaryTwist

/-- The four successive positive stabilizations of the one-strand unknot. -/
def fiveStrandUnknotWord : BraidWord 4 := artin [1,2,3,4]

/-- Insert the commutator after the standard five-strand unknot word. -/
def bigelowInsertion : BraidWord 4 := fiveStrandUnknotWord ++ bigelowWord

private def monomialColumn (j : Fin 4) : Array Polynomial :=
  Array.ofFn fun i : Fin 4 => if i = j then [(0,1)] else []

private def leftPolynomial (u : Array Polynomial) (j : Fin 4) : Polynomial :=
  if j.val = 0 then [] else u[j.val-1]!

private def rightPolynomial (u : Array Polynomial) (j : Fin 4) : Polynomial :=
  if j.val+1 < 4 then u[j.val+1]! else []

private def polynomialGenerator (c : Crossing 4) (u : Array Polynomial) : Array Polynomial :=
  Array.ofFn fun j : Fin 4 =>
    if j = c.index then
      match c.sign with
      | .positive => addShift (addShift (rightPolynomial u j) (leftPolynomial u j) 1 1) u[j.val]! 1 (-1)
      | .negative => addShift (addShift (leftPolynomial u j) (rightPolynomial u j) (-1) 1) u[j.val]! (-1) (-1)
    else u[j.val]!

private def polynomialWord (w : BraidWord 4) (u : Array Polynomial) : Array Polynomial :=
  w.foldr polynomialGenerator u

private theorem get_ofFn {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem polynomialWord_evaluate (t : Rat) (ht : t ≠ 0) (w : BraidWord 4)
    (u : Column4 Rat) (p : Array Polynomial) (hp : ∀ j : Fin 4, evaluate t p[j.val]! = u j) (i : Fin 4) :
    evaluate t (polynomialWord w p)[i.val]! = burauWord4 t t⁻¹ w u i := by
  induction w generalizing i with
  | nil => exact hp i
  | cons c w ih =>
    let q := polynomialWord w p
    have left (j : Fin 4) : evaluate t (leftPolynomial q j) =
        if j.val = 0 then 0 else burauWord4 t t⁻¹ w u ⟨j.val-1, by omega⟩ := by
      unfold leftPolynomial
      split
      · rfl
      · exact ih ⟨j.val-1, by omega⟩
    have right (j : Fin 4) : evaluate t (rightPolynomial q j) =
        if h : j.val+1 < 4 then burauWord4 t t⁻¹ w u ⟨j.val+1,h⟩ else 0 := by
      unfold rightPolynomial
      split
      · exact ih ⟨j.val+1, by omega⟩
      · rfl
    have center : evaluate t q[i.val]! = burauWord4 t t⁻¹ w u i := ih i
    change evaluate t (polynomialGenerator c q)[i.val]! = burauWord4 t t⁻¹ (c :: w) u i
    simp only [polynomialGenerator, get_ofFn, burauWord4, burauGenerator4]
    split
    · cases c.sign <;>
        simp only [evaluate_addShift _ ht, center, left i, right i, Rat.intCast_neg, Rat.intCast_one,
          Rat.zpow_one, Field.zpow_neg_one] <;> grind only
    · exact center

private theorem monomialColumn_evaluate (t : Rat) (j i : Fin 4) :
    evaluate t (monomialColumn j)[i.val]! = supported j 1 i := by
  rw [monomialColumn, get_ofFn]
  unfold supported
  split <;> simp [evaluate, Rat.add_zero, Rat.zpow_zero]

set_option maxHeartbeats 1800000 in
private theorem polynomialWord_bigelow (j : Fin 4) :
    polynomialWord bigelowWord (monomialColumn j) = monomialColumn j := by
  rcases fin_four j with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Bigelow's commutator is the identity on the standard reduced Burau
basis at every nonzero rational parameter. -/
theorem bigelowWord_reducedBurau_identity (t : Rat) (ht : t ≠ 0) (j : Fin 4) :
    burauWord4 t t⁻¹ bigelowWord (supported j 1) = supported j 1 := by
  funext i
  rw [← polynomialWord_evaluate t ht _ _ _ (monomialColumn_evaluate t j), polynomialWord_bigelow,
    monomialColumn_evaluate]

private theorem burauWord4_append (t ti : Rat) (u v : BraidWord 4) (x : Column4 Rat) :
    burauWord4 t ti (u ++ v) x = burauWord4 t ti u (burauWord4 t ti v x) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, burauWord4, ih]

/-- The insertion is invisible to the reduced Burau matrix. -/
theorem bigelowInsertion_sameBurau (t : Rat) (ht : t ≠ 0) (j : Fin 4) :
    burauWord4 t t⁻¹ bigelowInsertion (supported j 1) =
      burauWord4 t t⁻¹ fiveStrandUnknotWord (supported j 1) := by
  rw [bigelowInsertion, burauWord4_append, bigelowWord_reducedBurau_identity t ht]

/-- The insertion preserves the exponent sum of the base braid. -/
theorem bigelowInsertion_sameWrithe : writhe bigelowInsertion = writhe fiveStrandUnknotWord := by
  decide +kernel

/-- The base braid is Markov equivalent to the one-strand unknot. -/
theorem fiveStrandUnknotWord_isUnknot : IsUnknot ⟨4,fiveStrandUnknotWord⟩ := by
  let w₁ : BraidWord 1 := [⟨0,.positive⟩]
  let w₂ : BraidWord 2 := [⟨0,.positive⟩,⟨1,.positive⟩]
  let w₃ : BraidWord 3 := [⟨0,.positive⟩,⟨1,.positive⟩,⟨2,.positive⟩]
  have s₁ : MarkovEquivalent unknot ⟨1,w₁⟩ := .step (.stabilize [] .positive)
  have s₂ : MarkovEquivalent ⟨1,w₁⟩ ⟨2,w₂⟩ := .step (.stabilize w₁ .positive)
  have s₃ : MarkovEquivalent ⟨2,w₂⟩ ⟨3,w₃⟩ := .step (.stabilize w₂ .positive)
  have s₄ : MarkovEquivalent ⟨3,w₃⟩ ⟨4,fiveStrandUnknotWord⟩ := .step (.stabilize w₃ .positive)
  exact (s₁.trans (s₂.trans (s₃.trans s₄))).symm

/-- The base braid has the exact Jones coefficient function one. -/
theorem fiveStrandUnknotWord_unitJones :
    jonesCoefficient ⟨4,fiveStrandUnknotWord⟩ = oneCoefficient := by
  have p : ExactEvaluator.referencePolynomial ⟨4,fiveStrandUnknotWord⟩ = [(0,1)] := by
    decide +kernel
  funext e
  rw [← ExactEvaluator.referencePolynomial_correct, p]
  simp [coefficient, oneCoefficient]

/-- The insertion still has a one-component closure. -/
theorem bigelowInsertion_isKnot : IsKnot ⟨4,bigelowInsertion⟩ := by
  change componentCount (bigelowInsertion.map fun c => (c.index, .crossed)) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount]
  decide +kernel

/-!
## A modular certificate for the Jones evaluation
The 42-entry residue vectors record the scaled trace after consecutive
14-crossing chunks, starting at the right boundary. Lean checks the
transition equations one chunk at a time.
-/

private abbrev modStep := traceAtTwoModStep 11 Strands5.model
private abbrev modBase := traceAtTwoModBase 11 Strands5.model

private def insertionChunks : List (BraidWord 4) :=
  (List.range 9).map fun i => (bigelowInsertion.drop (14*i)).take 14

private theorem insertionChunks_flatten : insertionChunks.flatten = bigelowInsertion := by
  decide +kernel

private def verifyResidueSteps : List (BraidWord 4) → List (Array Int) → Prop
  | [], [final] => final = modBase
  | chunk :: chunks, final :: input :: rest =>
    final = chunk.foldr modStep input ∧ verifyResidueSteps chunks (input :: rest)
  | _, _ => False

private theorem verifyResidueSteps_sound (chunks : List (BraidWord 4)) (vectors : List (Array Int))
    (valid : verifyResidueSteps chunks vectors) :
    vectors.head! = chunks.flatten.foldr modStep modBase := by
  induction chunks generalizing vectors with
  | nil =>
    cases vectors with
    | nil => exact False.elim valid
    | cons final rest =>
      cases rest with
      | nil => exact valid
      | cons a rest => exact False.elim valid
  | cons chunk chunks ih =>
    cases vectors with
    | nil => exact False.elim valid
    | cons final rest =>
      cases rest with
      | nil => exact False.elim valid
      | cons input rest =>
        have h₁ : final = chunk.foldr modStep input := valid.1
        have h₂ : input = chunks.flatten.foldr modStep modBase := ih _ valid.2
        rw [List.flatten_cons, List.foldr_append]
        exact h₁.trans (congrArg (chunk.foldr modStep) h₂)

private def residueVectors : List (Array Int) :=
  [
    #[2, 1, 6, 1, 7, 5, 2, 7, 4, 4, 9, 9, 10, 10, 6, 8, 3, 1, 3, 2, 0, 5, 4, 6, 8, 2, 7, 5, 1, 10, 3, 9, 5, 4, 10, 4, 6, 2, 5, 10, 1, 7],
    #[1, 5, 4, 9, 5, 6, 2, 1, 5, 10, 7, 8, 2, 1, 1, 2, 8, 8, 3, 7, 4, 8, 9, 8, 4, 0, 7, 0, 2, 4, 7, 3, 6, 8, 10, 8, 6, 9, 0, 5, 3, 8],
    #[5, 0, 9, 3, 2, 9, 4, 1, 8, 6, 0, 0, 10, 5, 2, 7, 4, 8, 4, 0, 8, 7, 5, 5, 3, 10, 7, 2, 1, 3, 7, 1, 0, 9, 8, 8, 8, 3, 3, 4, 2, 2],
    #[6, 2, 0, 8, 9, 2, 8, 2, 0, 3, 9, 4, 8, 7, 4, 6, 6, 9, 6, 5, 6, 0, 8, 7, 6, 10, 6, 7, 9, 1, 2, 3, 10, 2, 3, 5, 6, 4, 0, 8, 2, 3],
    #[3, 4, 0, 1, 0, 1, 9, 1, 4, 0, 6, 9, 6, 9, 2, 5, 2, 4, 10, 10, 8, 5, 5, 9, 6, 7, 5, 7, 8, 4, 8, 1, 8, 5, 9, 3, 10, 10, 0, 0, 1, 1],
    #[6, 3, 1, 3, 8, 9, 4, 3, 4, 4, 0, 0, 9, 3, 3, 7, 0, 10, 2, 9, 4, 7, 2, 10, 2, 8, 7, 0, 0, 0, 6, 6, 10, 8, 1, 0, 10, 4, 6, 1, 5, 10],
    #[2, 3, 0, 3, 5, 0, 9, 6, 4, 4, 6, 2, 6, 3, 9, 0, 2, 1, 5, 1, 8, 2, 7, 6, 9, 7, 2, 10, 2, 6, 8, 5, 3, 3, 5, 8, 10, 3, 2, 5, 0, 6],
    #[2, 1, 8, 5, 2, 3, 10, 3, 2, 0, 5, 1, 2, 4, 9, 10, 10, 7, 10, 1, 2, 6, 1, 1, 5, 1, 5, 8, 1, 6, 9, 6, 6, 3, 8, 7, 3, 7, 8, 10, 2, 9],
    #[10, 10, 6, 8, 5, 1, 8, 5, 10, 7, 3, 7, 4, 4, 3, 6, 3, 4, 4, 8, 5, 9, 9, 8, 9, 9, 7, 7, 7, 7, 7, 4, 4, 4, 6, 4, 5, 9, 9, 9, 6, 3],
    #[1, 3, 3, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 9, 4, 4, 4, 9, 4, 5, 5, 5, 5, 4, 4]
  ]

set_option maxHeartbeats 2400000 in
private theorem residueVectors_verified : verifyResidueSteps insertionChunks residueVectors := by
  repeat' apply And.intro
  all_goals first | decide +kernel | cbv

/-- The scaled trace of the inserted word and the unit target have different
residues modulo eleven. -/
theorem bigelowInsertion_traceResidues :
    (traceAtTwoMod 11 Strands5.model bigelowInsertion)[Strands5.model.identity.val]! = 2 ∧
      unitTraceAtTwoMod 11 bigelowInsertion = 5 := by
  have trace := verifyResidueSteps_sound insertionChunks residueVectors residueVectors_verified
  rw [insertionChunks_flatten] at trace
  constructor
  · rw [show traceAtTwoMod 11 Strands5.model bigelowInsertion = residueVectors.head! from trace.symm]
    decide +kernel
  · cbv

private theorem bigelowInsertion_fails_atTwo : unitAtTwo Strands5.model bigelowInsertion ≠ true := by
  intro pass
  have eq := traceAtTwoMod_eq_of_unitAtTwo 11 Strands5.model bigelowInsertion pass
  rw [bigelowInsertion_traceResidues.1, bigelowInsertion_traceResidues.2] at eq
  exact (by decide : (2 : Int) ≠ 5) eq

/-- At bracket parameter two the inserted word differs from the unknot. -/
theorem bigelowInsertion_evalAtTwo_ne_one :
    evaluate 2 (ExactEvaluator.referencePolynomial ⟨4,bigelowInsertion⟩) ≠ 1 := by
  intro value
  exact bigelowInsertion_fails_atTwo
    ((unitAtTwo_iff_evaluate Strands5.model Strands5.vertical Strands5.closes_le
      Strands5.loops_le_one bigelowInsertion).mpr value)

/-- Inserting Bigelow's commutator in the standard five-strand unknot gives
a knot with nonunit Jones polynomial. -/
theorem bigelowInsertion_nonunit :
    jonesCoefficient ⟨4,bigelowInsertion⟩ ≠ oneCoefficient := by
  intro unit
  exact bigelowInsertion_fails_atTwo (unitAtTwo_of_unit Strands5.model Strands5.vertical
    Strands5.closes_le Strands5.loops_le_one bigelowInsertion unit)

/-- Two five-strand knot words with the same writhe and Burau matrix can
have different Jones coefficients. -/
theorem bigelowInsertion_changesJones :
    jonesCoefficient ⟨4,bigelowInsertion⟩ ≠ jonesCoefficient ⟨4,fiveStrandUnknotWord⟩ := by
  rw [fiveStrandUnknotWord_unitJones]
  exact bigelowInsertion_nonunit

/-- The five-dimensional Temperley–Lieb trace detects this insertion
at bracket parameter two. -/
theorem bigelowInsertion_fiveBlockTrace_atTwo_ne :
    fiveBlockTrace 2 bigelowInsertion ≠ fiveBlockTrace 2 fiveStrandUnknotWord := by
  intro sameBlock
  have nonzero : (2 : Rat) ≠ 0 := by decide
  have different := bigelowInsertion_evalAtTwo_ne_one
  have base : evaluate 2 (ExactEvaluator.referencePolynomial ⟨4,fiveStrandUnknotWord⟩) = 1 := by
    have coeff (e : Int) :
        coefficient (ExactEvaluator.referencePolynomial ⟨4,fiveStrandUnknotWord⟩) e =
          coefficient [(0,1)] e := by
      rw [ExactEvaluator.referencePolynomial_correct, fiveStrandUnknotWord_unitJones]
      simp [coefficient, oneCoefficient]
    rw [evaluate_congr 2 coeff]
    decide +kernel
  have squareInv : ((2 : Rat)^(-4 : Int))⁻¹ = (2 : Rat)^(4 : Int) := by decide +kernel
  have matrix (j : Fin 4) := bigelowInsertion_sameBurau ((2 : Rat)^(-4 : Int)) (by decide +kernel) j
  simp only [squareInv] at matrix
  have sameTrace : standardBurauTrace4 ((2 : Rat)^(-4 : Int)) ((2 : Rat)^(4 : Int)) bigelowInsertion =
      standardBurauTrace4 ((2 : Rat)^(-4 : Int)) ((2 : Rat)^(4 : Int)) fiveStrandUnknotWord := by
    simp only [standardBurauTrace4, matrix]
  have sameParity : parity bigelowInsertion = parity fiveStrandUnknotWord := by
    simp only [parity, bigelowInsertion_sameWrithe]
  have insert := evaluate_jones_burau 2 nonzero bigelowInsertion
  have start := evaluate_jones_burau 2 nonzero fiveStrandUnknotWord
  rw [sameTrace, sameBlock, sameParity, bigelowInsertion_sameWrithe, ← start, base] at insert
  have loop : loopValue 2 ≠ 0 := by decide +kernel
  apply different
  grind only

end Jones.TL₅
