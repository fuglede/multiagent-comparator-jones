import Proofs.ExactJonesEvaluator
import Proofs.GeneratorCut
import Proofs.LaurentConvolution
import Proofs.SingletonCutStateSum

/-!
# Jones factorization at a singleton generator

The defining coefficients of a braid with a singleton cut are the
Laurent convolution of the two interval closures.
-/

namespace Jones.SingletonCut

open BracketStateSum ClosureRowEdges ExactEvaluator Khovanov SparseLaurent

private def bracketTerms (w : BraidWord n) : Polynomial :=
  (bracketStates w).flatMap fun (rs, a) => shiftTerms (loopPolynomial (componentCount rs - 1)) a 1

private theorem coefficient_bracketTerms (w : BraidWord n) (e : Int) :
    coefficient (bracketTerms w) e =
      stateSum w (fun rs a => loopPowerCoefficient (componentCount rs - 1) (e-a)) := by
  unfold bracketTerms stateSum
  induction bracketStates w with
  | nil => rfl
  | cons st tail ih =>
    obtain ⟨rs, a⟩ := st
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, coefficient_append, coefficient_shiftTerms,
      coefficient_loopPolynomial, Int.one_mul, ih]

private theorem convolution_bracketTerms_left (w : BraidWord n) (p : Polynomial) (e : Int) :
    convolution (bracketTerms w) p e =
      stateSum w (fun rs a => convolution (loopPolynomial (componentCount rs - 1)) p (e-a)) := by
  unfold bracketTerms stateSum
  induction bracketStates w with
  | nil => rfl
  | cons st tail ih =>
    obtain ⟨rs, a⟩ := st
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, convolution_append_left,
      convolution_shift_left, Int.one_mul, ih]

private theorem convolution_bracketTerms_right (w : BraidWord n) (p : Polynomial) (e : Int) :
    convolution p (bracketTerms w) e =
      stateSum w (fun rs a => convolution p (loopPolynomial (componentCount rs - 1)) (e-a)) := by
  rw [convolution_comm p _, convolution_bracketTerms_left]
  simp only [convolution_comm _ p]

private theorem convolution_bracketTerms (u : BraidWord n) (v : BraidWord m) (e : Int) :
    convolution (bracketTerms u) (bracketTerms v) e =
      stateSum u (fun ru a => stateSum v (fun rv b =>
        loopPowerCoefficient ((componentCount ru - 1) + (componentCount rv - 1)) (e-(a+b)))) := by
  rw [convolution_bracketTerms_left]
  apply congrArg (stateSum u)
  funext ru a
  rw [convolution_bracketTerms_right]
  apply congrArg (stateSum v)
  funext rv b
  rw [convolution_loopPolynomial, show e-a-b = e-(a+b) by omega]

private theorem coefficients_normalizedTerms (w : BraidWord n) :
    coefficient (shiftTerms (bracketTerms w) (-3 * writhe w) (paritySign (writhe w))) =
      coefficient (referencePolynomial ⟨n,w⟩) := by
  funext e
  rw [referencePolynomial_correct, coefficient_shiftTerms, coefficient_bracketTerms,
    show e - -3 * writhe w = e + 3 * writhe w by omega]
  rfl

private theorem paritySign_sum (a b : Int) : paritySign (a+b) = paritySign a * paritySign b := by
  unfold paritySign
  rw [Int.add_emod]
  have ar : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have br : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ar with h | h <;> rcases br with g | g <;> simp [h,g]

/-- At the grouped cut, the Jones polynomial is the product of those of
the two interval closures. The sign of the cut crossing can be arbitrary. -/
theorem jonesCoefficient_product (s : Sign) (low : BraidWord left) (high : BraidWord right) (e : Int) :
    jonesCoefficient ⟨left + right + 1, word s low high⟩ e =
      convolution (referencePolynomial ⟨left,low⟩) (referencePolynomial ⟨right,high⟩) e := by
  rw [jonesCoefficient_stateSum s low high e,
    ← convolution_congr (coefficients_normalizedTerms low) (coefficients_normalizedTerms high),
    convolution_shift_left, convolution_shift_right, convolution_bracketTerms, ← Int.mul_assoc,
    ← paritySign_sum, show e - -3 * writhe low - -3 * writhe high = e + 3*(writhe low + writhe high) by omega]

private theorem exists_preimage (f : Crossing a → Crossing b) (w : BraidWord b)
    (all : ∀ c ∈ w, ∃ x, f x = c) : ∃ w' : BraidWord a, w'.map f = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons c w ih =>
    obtain ⟨x, hx⟩ := all c List.mem_cons_self
    obtain ⟨w', hw⟩ := ih (fun d hd => all d (List.mem_cons_of_mem _ hd))
    exact ⟨x :: w', by rw [List.map_cons, hx, hw]⟩

/-- The crossed rows of the grouped word use the crossed seam. -/
theorem crossed_word (s : Sign) (low : BraidWord left) (high : BraidWord right) :
    (word s low high).map (fun c => (c.index, .crossed)) =
      rows .crossed (low.map fun c => (c.index, .crossed)) (high.map fun c => (c.index, .crossed)) := by
  simp only [word, rows, List.map_cons, List.map_append, List.map_map]
  rfl

/-- Recover a narrow word from crossings lying in one lifted interval. -/
theorem exists_unlift (first width : Nat) (fits : first + width ≤ n) (w : BraidWord n)
    (bounds : ∀ c ∈ w, first ≤ c.index.val ∧ c.index.val < first + width) :
    ∃ narrow : BraidWord width, narrow.map (liftCrossing first fits) = w := by
  apply exists_preimage (liftCrossing first fits)
  intro c hc
  obtain ⟨lower,upper⟩ := bounds c hc
  obtain ⟨i,s⟩ := c
  change first ≤ i.val at lower
  change i.val < first + width at upper
  refine ⟨⟨⟨i.val-first,by omega⟩,s⟩,?_⟩
  have offset : i.val-first+first = i.val := by omega
  simp only [liftCrossing, ResolutionColumnInterval.liftRow, Crossing.mk.injEq, and_true]
  exact Fin.ext offset

/-- Recover the two interval words in their own generator coordinates. -/
theorem unshift_intervals (rest : BraidWord (left+right+1)) :
    ∃ low : BraidWord left, ∃ high : BraidWord right,
      low.map (liftCrossing 0 (by omega)) = GeneratorCut.lower left rest ∧
        high.map (liftCrossing (left+1) (by omega)) = GeneratorCut.upper left rest := by
  obtain ⟨low,hl⟩ := exists_unlift 0 left (by omega) (GeneratorCut.lower left rest) (by
    intro c hc
    have below : c.index.val < left := of_decide_eq_true (List.mem_filter.mp hc).2
    exact ⟨Nat.zero_le _, by omega⟩)
  obtain ⟨high,hh⟩ := exists_unlift (left+1) right (by omega) (GeneratorCut.upper left rest) (by
    intro c hc
    have low : left < c.index.val := of_decide_eq_true (List.mem_filter.mp hc).2
    exact ⟨low, by have := c.index.isLt; omega⟩)
  exact ⟨low,high,hl,hh⟩

/-- Unshift the two generator intervals after singleton grouping, retaining
the word relation, the knot property, and the coefficient product for the
same pair of narrower words. -/
theorem factor_with_markov (front back : BraidWord (left + right + 1)) (s : Sign)
    (unique : ∀ c ∈ back ++ front, c.index.val ≠ left) :
    ∃ low : BraidWord left, ∃ high : BraidWord right,
      MarkovEquivalent ⟨left + right + 1, front ++ ⟨seam left right,s⟩ :: back⟩
        ⟨left + right + 1, word s low high⟩ ∧
      (IsKnot ⟨left + right + 1, front ++ ⟨seam left right,s⟩ :: back⟩ →
        IsKnot ⟨left,low⟩ ∧ IsKnot ⟨right,high⟩) ∧
      ∀ e, jonesCoefficient ⟨left + right + 1, front ++ ⟨seam left right,s⟩ :: back⟩ e =
        convolution (referencePolynomial ⟨left,low⟩) (referencePolynomial ⟨right,high⟩) e := by
  have grouped := GeneratorCut.group_singleton front back ⟨seam left right,s⟩ unique
  have counts := GeneratorCut.componentCount_group_singleton front back ⟨seam left right,s⟩ unique
  dsimp only [seam] at grouped counts
  obtain ⟨low, high, hl, hh⟩ := unshift_intervals (left := left) (right := right) (back ++ front)
  rw [← hl, ← hh] at grouped counts
  refine ⟨low, high, grouped.1, ?_, fun e => ?_⟩
  · intro knot
    have single := counts.symm.trans knot
    change componentCount ((word s low high).map fun c => (c.index,.crossed)) = 1 at single
    rw [crossed_word] at single
    exact counts_one_of_crossed _ _ single
  · exact (congrFun grouped.2 e).trans (jonesCoefficient_product s low high e)

/-- Group a singleton crossing and retain the factor knot and coefficient facts. -/
theorem factor (front back : BraidWord (left + right + 1)) (s : Sign)
    (unique : ∀ c ∈ back ++ front, c.index.val ≠ left) :
    ∃ low : BraidWord left, ∃ high : BraidWord right,
      MarkovEquivalent ⟨left + right + 1, front ++ ⟨seam left right,s⟩ :: back⟩
        ⟨left + right + 1, word s low high⟩ ∧
      (IsKnot ⟨left + right + 1, front ++ ⟨seam left right,s⟩ :: back⟩ →
        IsKnot ⟨left,low⟩ ∧ IsKnot ⟨right,high⟩) ∧
      ∀ e, jonesCoefficient ⟨left + right + 1, front ++ ⟨seam left right,s⟩ :: back⟩ e =
        convolution (referencePolynomial ⟨left,low⟩) (referencePolynomial ⟨right,high⟩) e :=
  factor_with_markov front back s unique

/-- A generator occurring exactly once factors every Jones coefficient
of the original word through the two generator intervals. -/
theorem jonesCoefficient_product_of_singleton (front back : BraidWord (left + right + 1)) (s : Sign)
    (unique : ∀ c ∈ back ++ front, c.index.val ≠ left) :
    ∃ low : BraidWord left, ∃ high : BraidWord right,
      MarkovEquivalent ⟨left + right + 1, front ++ ⟨seam left right,s⟩ :: back⟩
        ⟨left + right + 1, word s low high⟩ ∧
      ∀ e, jonesCoefficient ⟨left + right + 1, front ++ ⟨seam left right,s⟩ :: back⟩ e =
        convolution (referencePolynomial ⟨left,low⟩) (referencePolynomial ⟨right,high⟩) e := by
  obtain ⟨low, high, markov, _, coefficients⟩ := factor_with_markov front back s unique
  exact ⟨low, high, markov, coefficients⟩

/-- Factor the coefficients at a singleton generator given by any valid
index, with each smaller word written on its own interval of strands. -/
theorem jonesCoefficient_product_at (front back : BraidWord n) (c : Crossing n)
    (unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val) :
    ∃ low : BraidWord c.index.val, ∃ high : BraidWord (n - (c.index.val+1)),
      ∀ e, jonesCoefficient ⟨n, front ++ c :: back⟩ e =
        convolution (referencePolynomial ⟨c.index.val,low⟩)
          (referencePolynomial ⟨n-(c.index.val+1),high⟩) e := by
  obtain ⟨⟨cut, bound⟩, s⟩ := c
  dsimp only at unique ⊢
  generalize size : n - (cut+1) = width
  have total : n = cut + width + 1 := by omega
  subst n
  obtain ⟨low, high, _, coefficients⟩ := jonesCoefficient_product_of_singleton front back s unique
  exact ⟨low, high, coefficients⟩

/-- The factorization of a knot closure at a singleton generator
has two knot closures as its factors. -/
theorem jonesCoefficient_product_at_knot (front back : BraidWord n) (c : Crossing n)
    (unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val)
    (knot : IsKnot ⟨n, front ++ c :: back⟩) :
    ∃ low : BraidWord c.index.val, ∃ high : BraidWord (n - (c.index.val+1)),
      IsKnot ⟨c.index.val,low⟩ ∧ IsKnot ⟨n-(c.index.val+1),high⟩ ∧
      ∀ e, jonesCoefficient ⟨n, front ++ c :: back⟩ e =
        convolution (referencePolynomial ⟨c.index.val,low⟩)
          (referencePolynomial ⟨n-(c.index.val+1),high⟩) e := by
  obtain ⟨⟨cut, bound⟩, s⟩ := c
  dsimp only at unique ⊢
  generalize size : n - (cut+1) = width
  have total : n = cut + width + 1 := by omega
  subst n
  obtain ⟨low, high, _, both, coefficients⟩ := factor_with_markov front back s unique
  exact ⟨low, high, (both knot).1, (both knot).2, coefficients⟩

end Jones.SingletonCut
