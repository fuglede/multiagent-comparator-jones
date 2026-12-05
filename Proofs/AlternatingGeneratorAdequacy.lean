import Proofs.DisjointCapSwitch
import Proofs.KhovanovAdequacy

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

open Khovanov.Adequacy DisjointCapSwitch

private theorem disjoint_corner (w : BraidWord n) (alternate : AlternatingGeneratorSigns w) (base : Bool) :
    DisjointCaps (cornerRows base w) := by
  intro i j hi hj different
  obtain ⟨a,ha,ae⟩ := List.mem_map.mp hi
  obtain ⟨b,hb,be⟩ := List.mem_map.mp hj
  have ai : a.index = i := congrArg Prod.fst ae
  have bj : b.index = j := congrArg Prod.fst be
  have ac : cornerCup base a.sign = true := congrArg Prod.snd ae
  have bc : cornerCup base b.sign = true := congrArg Prod.snd be
  have signs : a.sign = b.sign := by
    cases base <;> cases h₁ : a.sign <;> cases h₂ : b.sign <;> simp_all [cornerCup]
  by_cases far : i.val+1 < j.val ∨ j.val+1 < i.val
  · exact far
  · have ne : i.val ≠ j.val := fun val => different (Fin.ext val)
    have adjacent : i.val+1 = j.val ∨ j.val+1 = i.val := by omega
    exact (alternate.opposite a ha b hb (by simpa only [ai,bj] using adjacent) signs).elim

private theorem count_corner_pair (w : BraidWord n) (alternate : AlternatingGeneratorSigns w)
    (base : Bool) (a : Crossing n) (member : a ∈ w) (cup : cornerCup base a.sign = true) :
    (cornerRows base w).count (a.index,true) = (w.map Crossing.index).count a.index := by
  simp only [cornerRows,List.count_eq_countP,List.countP_map,Function.comp_def]
  apply List.countP_congr
  intro b inWord
  simp only [beq_iff_eq,Prod.mk.injEq]
  constructor
  · exact And.left
  · intro same
    exact ⟨same,by rw [alternate.uniform b inWord a member same,cup]⟩

/-- A corner loses a circle under every one-crossing smoothing change
if none of its cap generators occurs just once. -/
theorem adequate_corner (w : BraidWord n) (alternate : AlternatingGeneratorSigns w) (base : Bool)
    (repeatCap : ∀ c ∈ w, cornerCup base c.sign = true → 2 ≤ (w.map Crossing.index).count c.index) :
    IsAdequateAt ⟨n,w⟩ base := by
  apply adequateAt_of_corner_switch
  intro r i cup hr
  change (cornerRows base w)[r]? = some (i,cup) at hr
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp (List.mem_of_getElem? hr)
  have index : c.index = i := congrArg Prod.fst eq
  have flag : cornerCup base c.sign = cup := congrArg Prod.snd eq
  cases cup
  · apply merge_if_no_cap _ hr
    intro found
    obtain ⟨d,hd,ed⟩ := List.mem_map.mp found
    have same : d.index = i := congrArg Prod.fst ed
    have cap : cornerCup base d.sign = true := congrArg Prod.snd ed
    rw [alternate.uniform d hd c hc (same.trans index.symm),flag] at cap
    contradiction
  · have count := count_corner_pair w alternate base c hc flag
    rw [index] at count
    exact merge_if_repeated_cap _ hr (disjoint_corner w alternate base) (by
      rw [count,← index]
      exact repeatCap c hc flag)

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
