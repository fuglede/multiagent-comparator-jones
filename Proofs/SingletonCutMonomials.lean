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
  have member : i ∈ w.map Crossing.index := List.count_pos_iff.mp (by simp [once])
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
  obtain ⟨front, back, rfl⟩ := List.append_of_mem hc
  change ((front ++ c :: back).map Crossing.index).count c.index = 1 at once
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at once
  have unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val := by
    intro d hd equal
    have same : d.index = c.index := Fin.ext equal
    have found : c.index ∈ (back ++ front).map Crossing.index := List.mem_map.mpr ⟨d,hd,same⟩
    have positive := List.count_pos_iff.mpr found
    simp only [List.map_append, List.count_append] at positive
    omega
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
