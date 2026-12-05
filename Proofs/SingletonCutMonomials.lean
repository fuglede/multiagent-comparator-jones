import Proofs.JonesFirstMoment
import Proofs.LaurentUnits
import Proofs.SingletonCutProduct

/-!
# Monomial Jones factors of a unit product at a singleton cut
-/

namespace Jones.SingletonCut

open ExactEvaluator SparseLaurent

/-- At a singleton generator of a knot with unit Jones polynomial, the
two interval closures are knots. Their Jones coefficients are unit
monomials of opposite degrees and the same sign. -/
theorem monomial_factors_of_unit (front back : BraidWord n) (c : Crossing n)
    (unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val)
    (knot : IsKnot ⟨n, front ++ c :: back⟩)
    (unit : jonesCoefficient ⟨n, front ++ c :: back⟩ = oneCoefficient) :
    ∃ low : BraidWord c.index.val, ∃ high : BraidWord (n - (c.index.val+1)),
      IsKnot ⟨c.index.val,low⟩ ∧ IsKnot ⟨n-(c.index.val+1),high⟩ ∧
      ∃ d a : Int, (a = 1 ∨ a = -1) ∧
        (∀ e, jonesCoefficient ⟨c.index.val,low⟩ e = if e = d then a else 0) ∧
        (∀ e, jonesCoefficient ⟨n-(c.index.val+1),high⟩ e = if e = -d then a else 0) := by
  obtain ⟨low, high, kl, kh, product⟩ := jonesCoefficient_product_at_knot front back c unique knot
  have cancels : convolution (referencePolynomial ⟨c.index.val,low⟩)
      (referencePolynomial ⟨n-(c.index.val+1),high⟩) = oneCoefficient :=
    funext fun e => (product e).symm.trans (congrFun unit e)
  obtain ⟨d,a,sign,left,right⟩ := monomials_of_convolution_one _ _ cancels
  exact ⟨low, high, kl, kh, d,a,sign,
    fun e => (referencePolynomial_correct _ e).symm.trans (left e),
    fun e => (referencePolynomial_correct _ e).symm.trans (right e)⟩

/-- A generator of multiplicity one in a unit-Jones knot gives monomial
Jones polynomials of opposite degrees on its two knot factors. -/
theorem monomial_factors_of_unit_at (b : Braid) (i : Fin b.gaps)
    (once : (b.word.map Crossing.index).count i = 1) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ low : BraidWord i.val, ∃ high : BraidWord (b.gaps - (i.val+1)),
      IsKnot ⟨i.val,low⟩ ∧ IsKnot ⟨b.gaps-(i.val+1),high⟩ ∧
      ∃ d a : Int, (a = 1 ∨ a = -1) ∧
        (∀ e, jonesCoefficient ⟨i.val,low⟩ e = if e = d then a else 0) ∧
        (∀ e, jonesCoefficient ⟨b.gaps-(i.val+1),high⟩ e = if e = -d then a else 0) := by
  obtain ⟨n,w⟩ := b
  obtain ⟨front, c, back, rfl, rfl, unique⟩ := GeneratorCut.split_of_count_one w i once
  exact monomial_factors_of_unit front back c unique knot unit

/-- Cutting a unit-Jones knot at a generator of multiplicity one
gives two knots whose Jones polynomials are both one. -/
theorem unitJones_factors_at (b : Braid) (i : Fin b.gaps)
    (once : (b.word.map Crossing.index).count i = 1) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ low : BraidWord i.val, ∃ high : BraidWord (b.gaps - (i.val+1)),
      IsKnot ⟨i.val,low⟩ ∧ IsKnot ⟨b.gaps-(i.val+1),high⟩ ∧
        jonesCoefficient ⟨i.val,low⟩ = oneCoefficient ∧
        jonesCoefficient ⟨b.gaps-(i.val+1),high⟩ = oneCoefficient := by
  obtain ⟨low, high, kl, kh, d, a, _, bl, bh⟩ := monomial_factors_of_unit_at b i once knot unit
  exact ⟨low, high, kl, kh, jonesCoefficient_eq_one_of_monomial _ kl d a bl,
    jonesCoefficient_eq_one_of_monomial _ kh (-d) a bh⟩

end Jones.SingletonCut
