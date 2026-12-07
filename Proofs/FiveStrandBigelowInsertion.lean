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

private theorem bigelowInsertion_fails_atTwo : unitAtTwo Strands5.model bigelowInsertion ≠ true := by
  intro pass
  have residue := unitAtTwoMod65521_of_unitAtTwo Strands5.model bigelowInsertion pass
  have rejected : unitAtTwoMod65521 Strands5.model bigelowInsertion = false := by
    decide +kernel
  exact (by decide : false ≠ true) (rejected.symm.trans residue)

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
