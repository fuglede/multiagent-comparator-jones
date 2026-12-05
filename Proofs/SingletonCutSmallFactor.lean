import Proofs.OverlapMarkovMoves
import Proofs.SingletonCutMonomials
import Proofs.TwoStrandDetection

/-!
# Removing a small unit-Jones factor at a singleton cut

A one-gap factor with unit Jones polynomial has an Artin reduction
to one crossing. In the product the lifted Artin reduction and
one stabilization remove the factor.
-/

namespace Jones.SingletonCut

open ExactEvaluator SparseLaurent

local infix:50 " ≈ₘ " => MarkovEquivalent

private theorem empty_word (w : BraidWord 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons c _ => exact Fin.elim0 c.index

/-- A lower factor on at most two strands with unit Jones polynomial
can be removed from an overlapping product. -/
theorem overlap_remove_small_low (low : BraidWord left) (high : BraidWord right)
    (small : left ≤ 1) (unit : jonesCoefficient ⟨left,low⟩ = oneCoefficient) :
    overlap low high ≈ₘ ⟨right,high⟩ := by
  cases left with
  | zero =>
    rw [empty_word low, overlap_empty_low]
    exact .refl _
  | succ left =>
    have zero : left = 0 := by omega
    subst left
    obtain ⟨s, reduce⟩ := TwoStrand.artin_single_of_unit low unit
    have moved := overlap_artin_low reduce high
    have removed : overlap ([⟨0,s⟩] : BraidWord 1) high ≈ₘ ⟨right,high⟩ := by
      have stab := (overlap_stabilize_low ([] : BraidWord 0) high s).symm
      simpa only [List.map_nil,List.nil_append,overlap_empty_low,Fin.last_zero] using stab
    exact moved.trans removed

/-- An upper factor on at most two strands with unit Jones polynomial
can be removed from an overlapping product. -/
theorem overlap_remove_small_high (low : BraidWord left) (high : BraidWord right)
    (small : right ≤ 1) (unit : jonesCoefficient ⟨right,high⟩ = oneCoefficient) :
    overlap low high ≈ₘ ⟨left,low⟩ := by
  cases right with
  | zero =>
    rw [empty_word high, overlap_empty_high]
    exact .refl _
  | succ right =>
    have zero : right = 0 := by omega
    subst right
    obtain ⟨s, reduce⟩ := TwoStrand.artin_single_of_unit high unit
    have moved := overlap_artin_high low reduce
    have removed : overlap low ([⟨0,s⟩] : BraidWord 1) ≈ₘ ⟨left,low⟩ := by
      have stab := (overlap_stabilize_high low ([] : BraidWord 0) s).symm
      simpa only [List.map_nil,List.nil_append,overlap_empty_high,Fin.last_zero] using stab
    exact moved.trans removed

private theorem overlap_unit_factors (front back : BraidWord (left+right+1)) (s : Sign)
    (unique : ∀ c ∈ back ++ front, c.index.val ≠ left)
    (knot : IsKnot ⟨left+right+1,front ++ ⟨seam left right,s⟩ :: back⟩)
    (unit : jonesCoefficient ⟨left+right+1,front ++ ⟨seam left right,s⟩ :: back⟩ = oneCoefficient) :
    ∃ low : BraidWord left, ∃ high : BraidWord right,
      MarkovEquivalent ⟨left+right+1,front ++ ⟨seam left right,s⟩ :: back⟩ (overlap low high) ∧
      IsKnot ⟨left,low⟩ ∧ IsKnot ⟨right,high⟩ ∧
      jonesCoefficient ⟨left,low⟩ = oneCoefficient ∧ jonesCoefficient ⟨right,high⟩ = oneCoefficient := by
  obtain ⟨low, high, markov, both, product⟩ := factor_with_markov front back s unique
  obtain ⟨kl,kh⟩ := both knot
  have productOne : convolution (referencePolynomial ⟨left,low⟩) (referencePolynomial ⟨right,high⟩) = oneCoefficient :=
    funext fun e => (product e).symm.trans (congrFun unit e)
  obtain ⟨d,a,_,lp,hp⟩ := monomials_of_convolution_one _ _ productOne
  refine ⟨low,high,markov.trans (word_markov_overlap s low high),kl,kh,?_,?_⟩
  · exact jonesCoefficient_eq_one_of_monomial _ kl d a (fun e =>
      (referencePolynomial_correct _ e).symm.trans (lp e))
  · exact jonesCoefficient_eq_one_of_monomial _ kh (-d) a (fun e =>
      (referencePolynomial_correct _ e).symm.trans (hp e))

/-- A singleton cut with at most one gap on one side reduces a unit-Jones
knot to a unit-Jones knot on fewer strands. -/
theorem reduce_unitJones_small_factor (front back : BraidWord n) (c : Crossing n)
    (unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val)
    (small : c.index.val ≤ 1 ∨ n-(c.index.val+1) ≤ 1)
    (knot : IsKnot ⟨n,front ++ c :: back⟩)
    (unit : jonesCoefficient ⟨n,front ++ c :: back⟩ = oneCoefficient) :
    ∃ b : Braid, b.gaps < n ∧ MarkovEquivalent ⟨n,front ++ c :: back⟩ b ∧
      IsKnot b ∧ jonesCoefficient b = oneCoefficient := by
  obtain ⟨⟨cut, bound⟩,s⟩ := c
  dsimp only at unique small
  generalize size : n-(cut+1) = width at small
  have all : n = cut+width+1 := by omega
  subst n
  obtain ⟨low,high,marked,kl,kh,ul,uh⟩ := overlap_unit_factors front back s unique knot unit
  rcases small with small | small
  · exact ⟨⟨width,high⟩,by change width < cut+width+1; omega,marked.trans (overlap_remove_small_low low high small ul),kh,uh⟩
  · exact ⟨⟨cut,low⟩,by change cut < cut+width+1; omega,marked.trans (overlap_remove_small_high low high small uh),kl,ul⟩

/-- Remove a small interval from a unit-Jones knot at a generator
of multiplicity one. -/
theorem reduce_unitJones_small_factor_at (b : Braid) (i : Fin b.gaps)
    (once : (b.word.map Crossing.index).count i = 1)
    (small : i.val ≤ 1 ∨ b.gaps-(i.val+1) ≤ 1)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    ∃ smaller : Braid, smaller.gaps < b.gaps ∧ MarkovEquivalent b smaller ∧
      IsKnot smaller ∧ jonesCoefficient smaller = oneCoefficient := by
  obtain ⟨n,w⟩ := b
  obtain ⟨front,c,back,rfl,rfl,unique⟩ := GeneratorCut.split_of_count_one w i once
  exact reduce_unitJones_small_factor front back c unique small knot unit

/-- A counterexample of minimum width cannot have a singleton
generator within either of the first or last two gaps. -/
theorem minimal_counterexample_no_small_singleton (b : Braid)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (minimal : ∀ a : Braid, a.gaps < b.gaps → IsKnot a → jonesCoefficient a = oneCoefficient → IsUnknot a)
    (i : Fin b.gaps) (small : i.val ≤ 1 ∨ b.gaps-(i.val+1) ≤ 1) :
    (b.word.map Crossing.index).count i ≠ 1 := by
  intro once
  obtain ⟨a, lower, move, aKnot, aUnit⟩ := reduce_unitJones_small_factor_at b i once small knot unit
  exact nontrivial (move.trans (minimal a lower aKnot aUnit))

end Jones.SingletonCut
