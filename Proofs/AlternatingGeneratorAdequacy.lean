import Proofs.AdjacentTwistAdequacy

/-! Braid words with alternating generator signs have adequate corners
when no generator occurs exactly once. -/

namespace Jones

/-- Every generator has a uniform sign, and adjacent generators
present in the word have opposite signs. -/
structure AlternatingGeneratorSigns (w : BraidWord n) : Prop where
  uniform : ∀ a ∈ w, ∀ b ∈ w, a.index = b.index → a.sign = b.sign
  opposite : ∀ a ∈ w, ∀ b ∈ w,
    a.index.val+1 = b.index.val ∨ b.index.val+1 = a.index.val → a.sign ≠ b.sign

namespace AlternatingGeneratorSigns

open Khovanov.Adequacy

/-- A corner loses a circle under every one-crossing smoothing change
if none of its cap generators occurs just once. -/
theorem adequate_corner (w : BraidWord n) (alternate : AlternatingGeneratorSigns w) (base : Bool)
    (repeatCap : ∀ c ∈ w, cornerCup base c.sign = true → 2 ≤ (w.map Crossing.index).count c.index) :
    IsAdequateAt ⟨n,w⟩ base := by
  apply AdjacentTwistAdequacy.adequate_corner w alternate.uniform base
  intro r c atCrossing cup
  have hc := List.mem_of_getElem? atCrossing
  refine .inr ⟨repeatCap c hc cup,?_⟩
  intro d hd same different
  by_cases far : c.index.val+1 < d.index.val ∨ d.index.val+1 < c.index.val
  · exact far
  · have ne : d.index.val ≠ c.index.val := fun val => different (Fin.ext val)
    have adjacent : c.index.val+1 = d.index.val ∨ d.index.val+1 = c.index.val := by omega
    exact (alternate.opposite c hc d hd adjacent same.symm).elim

/-- A nonempty alternating-generator word with no singleton generator
has a nonunit Jones polynomial. -/
theorem nonunit_of_no_singletons (w : BraidWord n) (alternate : AlternatingGeneratorSigns w)
    (noSingleton : ∀ i : Fin n, (w.map Crossing.index).count i ≠ 1) (nonempty : w ≠ []) :
    jonesCoefficient ⟨n,w⟩ ≠ oneCoefficient := by
  have repeated (base : Bool) (c : Crossing n) (hc : c ∈ w) (_ : cornerCup base c.sign = true) :
      2 ≤ (w.map Crossing.index).count c.index := by
    have pos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Crossing.index) hc)
    have ne := noSingleton c.index
    omega
  intro unit
  exact nonempty (word_eq_nil_of_jones_unit _ (hasSaddleBound _) (adequate_corner w alternate false (repeated false))
    (adequate_corner w alternate true (repeated true)) unit)

end AlternatingGeneratorSigns
end Jones
