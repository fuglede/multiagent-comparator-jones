import Proofs.SingletonWidthReduction
import Proofs.SingletonCutMonomials

/-!
# Grouping overlapping braid factors at separated adjacent generators

Across a split between two neighboring generators, only those two
generators can obstruct stable grouping by distant commutations.
When their cyclic order admits the grouping, the same knot and
Jones factorization as for a singleton cut applies to the overlap.
-/

namespace Jones.OverlapPartition

open SingletonCut SignedArtin SignedBraidStairs
open ExactEvaluator SparseLaurent

local infix:50 " ≈ₐ " => Equivalent

/-- The first upper generator never precedes the last lower generator. -/
def OrderedAt (split : Nat) (w : BraidWord n) : Prop :=
  w.Pairwise fun c d => c.index.val ≠ split ∨ d.index.val+1 ≠ split

/-- A cyclic rotation puts every occurrence of the last lower
generator before every occurrence of the first upper generator. -/
def SeparatedAt (split : Nat) (w : BraidWord n) : Prop :=
  ∃ front back, w = front ++ back ∧ OrderedAt split (back ++ front)

private def inLower (split : Nat) (c : Crossing n) : Bool := decide (c.index.val < split)

private theorem group_ordered (split : Nat) (w : BraidWord n) (ordered : OrderedAt split w) :
    w ≈ₐ w.filter (inLower split) ++ w.filter (fun c => !inLower split c) := by
  induction w with
  | nil => exact .refl _
  | cons c w ih =>
    obtain ⟨pair,tail⟩ := List.pairwise_cons.mp ordered
    have grouped := (ih tail).context [c] []
    by_cases low : c.index.val < split
    · simpa only [inLower, List.filter_cons, low, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
        List.append_nil, List.cons_append, List.nil_append] using grouped
    · have move := commute_words [c] (w.filter (inLower split)) (by
        intro a ha d hd
        rw [List.mem_singleton.mp ha]
        obtain ⟨member,inLow⟩ := List.mem_filter.mp hd
        have below : d.index.val < split := of_decide_eq_true inLow
        have sep := pair d member
        right
        rcases sep with h | h <;> omega)
      have step := move.context [] (w.filter (fun d => !inLower split d))
      simpa only [inLower, List.filter_cons, low, decide_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
        List.append_nil, List.cons_append, List.nil_append, List.append_assoc] using grouped.trans (by
          simpa only [inLower, List.append_nil, List.cons_append, List.nil_append, List.append_assoc] using step)

/-- An ordered cyclic split gives a Markov-equivalent overlapping
product, using the original crossings with their signs. -/
theorem group_separated (w : BraidWord (left+right)) (separated : SeparatedAt left w) :
    ∃ low : BraidWord left, ∃ high : BraidWord right,
      MarkovEquivalent ⟨left+right,w⟩ (overlap low high) ∧ (overlap low high).word.Perm w := by
  obtain ⟨front,back,rfl,ordered⟩ := separated
  let body := back ++ front
  let L := body.filter (inLower left)
  let R := body.filter (fun c => !inLower left c)
  obtain ⟨low,hl⟩ := exists_unlift 0 left (by omega) L (by
    intro c hc
    have below : c.index.val < left := of_decide_eq_true (List.mem_filter.mp hc).2
    exact ⟨Nat.zero_le _, by omega⟩)
  obtain ⟨high,hh⟩ := exists_unlift left right (by omega) R (by
    intro c hc
    have upper := (List.mem_filter.mp hc).2
    have below := c.index.isLt
    have high : ¬ c.index.val < left := by
      intro low
      simp [inLower, low] at upper
    exact ⟨by omega,below⟩)
  have grouped := group_ordered left body ordered
  change body ≈ₐ L ++ R at grouped
  have words : (overlap low high).word = L ++ R := by
    change low.map (liftCrossing 0 _) ++ high.map (liftCrossing left _) = _
    rw [hl,hh]
    rfl
  refine ⟨low,high, (MarkovEquivalent.step (.cycle front back)).trans ?_, ?_⟩
  · change MarkovEquivalent ⟨left+right,body⟩ ⟨left+right,(overlap low high).word⟩
    rw [words]
    exact grouped.markov
  · rw [words]
    exact (List.filter_append_perm (inLower left) body).trans List.perm_append_comm

/-- The two factor closures of a knot overlap are knots. -/
theorem overlap_knot_factors (low : BraidWord left) (high : BraidWord right)
    (knot : IsKnot (overlap low high)) : IsKnot ⟨left,low⟩ ∧ IsKnot ⟨right,high⟩ := by
  have wide := SingletonCut.isKnot_of_markov (word_markov_overlap .positive low high).symm knot
  change componentCount ((word .positive low high).map (fun c => (c.index,.crossed))) = 1 at wide
  rw [crossed_word] at wide
  exact counts_one_of_crossed _ _ wide

/-- The Jones coefficient function of the overlap is the convolution
of the factor Jones coefficient functions. -/
theorem overlap_jones_product (low : BraidWord left) (high : BraidWord right) (e : Int) :
    jonesCoefficient (overlap low high) e =
      convolution (referencePolynomial ⟨left,low⟩) (referencePolynomial ⟨right,high⟩) e :=
  (congrFun (jonesCoefficient_markov (word_markov_overlap .positive low high)) e).symm.trans
    (jonesCoefficient_product .positive low high e)

/-- If an overlap is a unit-Jones knot, each factor is a unit-Jones knot. -/
theorem overlap_unit_knot_factors (low : BraidWord left) (high : BraidWord right)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient) :
    IsKnot ⟨left,low⟩ ∧ IsKnot ⟨right,high⟩ ∧
      jonesCoefficient ⟨left,low⟩ = oneCoefficient ∧ jonesCoefficient ⟨right,high⟩ = oneCoefficient := by
  obtain ⟨kl,kh⟩ := overlap_knot_factors low high knot
  have product : convolution (referencePolynomial ⟨left,low⟩)
      (referencePolynomial ⟨right,high⟩) = oneCoefficient :=
    funext fun e => (overlap_jones_product low high e).symm.trans (congrFun unit e)
  obtain ⟨d,a,_,hl,hh⟩ := monomials_of_convolution_one _ _ product
  refine ⟨kl,kh,?_,?_⟩
  · exact jonesCoefficient_eq_one_of_monomial _ kl d a
      (fun e => (referencePolynomial_correct _ e).symm.trans (hl e))
  · exact jonesCoefficient_eq_one_of_monomial _ kh (-d) a
      (fun e => (referencePolynomial_correct _ e).symm.trans (hh e))

private theorem lift_index_count (first width : Nat) (fits : first+width ≤ n)
    (w : BraidWord width) (i : Fin width) :
    ((w.map (liftCrossing first fits)).map Crossing.index).count ⟨i.val+first, by have := i.isLt; omega⟩ =
      (w.map Crossing.index).count i := by
  simp only [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro c _
  simp only [Function.comp_apply, beq_iff_eq]
  constructor
  · intro eq
    apply Fin.ext
    have vals := congrArg Fin.val eq
    change c.index.val+first = i.val+first at vals
    omega
  · intro eq
    exact Fin.ext (by change c.index.val+first = i.val+first; rw [eq])

/-- An index in the lower interval keeps its lower-factor multiplicity
in the overlap. -/
theorem overlap_count_lower (low : BraidWord left) (high : BraidWord right) (i : Fin left) :
    ((overlap low high).word.map Crossing.index).count (⟨i.val,by have := i.isLt; omega⟩ : Fin (left+right)) =
      (low.map Crossing.index).count i := by
  simp only [overlap, List.map_append, List.count_append]
  have noHigh : (⟨i.val,by have := i.isLt; omega⟩ : Fin (left+right)) ∉
      (high.map (liftCrossing left (by omega))).map Crossing.index := by
    intro member
    rw [List.map_map] at member
    obtain ⟨c,_,eq⟩ := List.mem_map.mp member
    have same := congrArg Fin.val eq
    change c.index.val+left = i.val at same
    have bound := i.isLt
    omega
  rw [List.count_eq_zero.mpr noHigh, Nat.add_zero]
  simpa only [Nat.add_zero] using lift_index_count 0 left (by omega : 0+left ≤ left+right) low i

/-- An index in the upper interval keeps its upper-factor multiplicity
after shifting into the overlap. -/
theorem overlap_count_upper (low : BraidWord left) (high : BraidWord right) (i : Fin right) :
    ((overlap low high).word.map Crossing.index).count (⟨i.val+left,by have := i.isLt; omega⟩ : Fin (left+right)) =
      (high.map Crossing.index).count i := by
  simp only [overlap, List.map_append, List.count_append]
  have noLow : (⟨i.val+left,by have := i.isLt; omega⟩ : Fin (left+right)) ∉
      (low.map (liftCrossing 0 (by omega))).map Crossing.index := by
    intro member
    rw [List.map_map] at member
    obtain ⟨c,_,eq⟩ := List.mem_map.mp member
    have same := congrArg Fin.val eq
    change c.index.val+0 = i.val+left at same
    have bound := c.index.isLt
    omega
  rw [List.count_eq_zero.mpr noLow, Nat.zero_add]
  exact lift_index_count left right (by omega) high i

end Jones.OverlapPartition
