import Proofs.JonesFirstMomentAtOne
import Proofs.LaurentUnits
import Proofs.SingletonCutProduct

/-! Unit Jones polynomials factor at a singleton generator of a knot braid. -/

namespace Jones.SingletonCut

open ExactEvaluator SparseLaurent

/-- Knot factors of a unit coefficient convolution both have unit Jones
coefficients. The monomial units cannot carry a nonzero Jones degree. -/
theorem unit_factors_of_convolution_one {a b : Braid} (knotA : IsKnot a) (knotB : IsKnot b)
    (unit : convolution (referencePolynomial a) (referencePolynomial b) = oneCoefficient) :
    jonesCoefficient a = oneCoefficient ∧ jonesCoefficient b = oneCoefficient := by
  obtain ⟨d,k,_,ha,hb⟩ := monomials_of_convolution_one _ _ unit
  exact ⟨jones_monomial_eq_one knotA d k (fun e => (referencePolynomial_correct _ e).symm.trans (ha e)),
    jones_monomial_eq_one knotB (-d) k (fun e => (referencePolynomial_correct _ e).symm.trans (hb e))⟩

/-- In the Markov-equivalent grouped word, the two interval closures are
knots and their polynomials are both unit exactly when the original is. -/
theorem unit_factors_of_singleton (front back : BraidWord (left+right+1)) (s : Sign)
    (unique : ∀ c ∈ back ++ front, c.index.val ≠ left)
    (knot : IsKnot ⟨left+right+1,front ++ ⟨seam left right,s⟩ :: back⟩) :
    ∃ low : BraidWord left, ∃ high : BraidWord right,
      MarkovEquivalent ⟨left+right+1,front ++ ⟨seam left right,s⟩ :: back⟩
          ⟨left+right+1,word s low high⟩ ∧
      IsKnot ⟨left,low⟩ ∧ IsKnot ⟨right,high⟩ ∧
      (jonesCoefficient ⟨left+right+1,front ++ ⟨seam left right,s⟩ :: back⟩ = oneCoefficient ↔
        jonesCoefficient ⟨left,low⟩ = oneCoefficient ∧ jonesCoefficient ⟨right,high⟩ = oneCoefficient) := by
  obtain ⟨low,high,markov,knotFactors,product⟩ := factor front back s unique
  obtain ⟨lowKnot,highKnot⟩ := knotFactors knot
  refine ⟨low,high,markov,lowKnot,highKnot,?_⟩
  constructor
  · intro unit
    have cancels : convolution (referencePolynomial ⟨left,low⟩)
        (referencePolynomial ⟨right,high⟩) = oneCoefficient :=
      funext fun e => (product e).symm.trans (congrFun unit e)
    exact unit_factors_of_convolution_one lowKnot highKnot cancels
  · rintro ⟨lowUnit,highUnit⟩
    have same {b : Braid} (unit : jonesCoefficient b = oneCoefficient) :
        coefficient (referencePolynomial b) = coefficient [(0,1)] := by
      funext e
      rw [referencePolynomial_correct,unit]
      simp [coefficient,oneCoefficient]
    funext e
    rw [product,convolution_congr (same lowUnit) (same highUnit)]
    simp [convolution,coefficient,oneCoefficient]

/-- A singleton generator of an arbitrary knot braid gives two explicitly
grouped knot factors with the same unit-polynomial criterion. -/
theorem unit_factors_at (b : Braid) (i : Fin b.gaps)
    (once : (b.word.map Crossing.index).count i = 1) (knot : IsKnot b) :
    ∃ low : BraidWord i.val, ∃ high : BraidWord (b.gaps-(i.val+1)), ∃ s : Sign,
      MarkovEquivalent b ⟨i.val+(b.gaps-(i.val+1))+1,word s low high⟩ ∧
      IsKnot ⟨i.val,low⟩ ∧ IsKnot ⟨b.gaps-(i.val+1),high⟩ ∧
      (jonesCoefficient b = oneCoefficient ↔ jonesCoefficient ⟨i.val,low⟩ = oneCoefficient ∧
        jonesCoefficient ⟨b.gaps-(i.val+1),high⟩ = oneCoefficient) := by
  obtain ⟨n,w⟩ := b
  have member : i ∈ w.map Crossing.index := List.count_pos_iff.mp (by simp [once])
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  obtain ⟨front,back,rfl⟩ := List.append_of_mem hc
  change ((front ++ c :: back).map Crossing.index).count c.index = 1 at once
  simp only [List.map_append,List.map_cons,List.count_append,List.count_cons_self] at once
  have unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val := by
    intro d hd equal
    have same : d.index = c.index := Fin.ext equal
    have found : c.index ∈ (back ++ front).map Crossing.index := List.mem_map.mpr ⟨d,hd,same⟩
    have positive := List.count_pos_iff.mpr found
    simp only [List.map_append,List.count_append] at positive
    omega
  obtain ⟨⟨cut,bound⟩,s⟩ := c
  dsimp only at unique ⊢
  generalize size : n-(cut+1) = right
  have total : n = cut+right+1 := by omega
  subst n
  obtain ⟨low,high,markov,kl,kh,iffUnit⟩ := unit_factors_of_singleton front back s unique knot
  exact ⟨low,high,s,markov,kl,kh,iffUnit⟩

end Jones.SingletonCut
