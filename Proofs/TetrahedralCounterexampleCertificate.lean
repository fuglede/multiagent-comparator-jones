import Proofs.TetrahedralColoring
import Proofs.BraidColoring

/-! A checked tetrahedral coloring certifies nontriviality in the
challenge's Markov model. -/

namespace Jones.TemperleyLiebZero.Tensor.FourSymbols

open Lean.Grind
open BraidColoring (Quandle crossing propagate)

/-- The tetrahedral quandle over the four-element field. -/
def tetrahedralQuandle : Quandle F4 where
  over := affine F4.generator
  undo := affine F4.generatorInverse
  undo_over x y := by unfold affine; grind only [F4.generator_mul_inverse]
  over_undo x y := by unfold affine; grind only [F4.generator_mul_inverse]
  diagonal x := by unfold affine; grind only
  distribute x y z := by unfold affine; grind only

private def colorList (cols : Nat) (v : Nat → α) : List α := (List.range cols).map v

private theorem propagate_singleton_palette {α : Type} (q : Quandle α) (c : Crossing n) (v : Nat → α) :
    propagate q [c] (colorList (n+1) v) =
      colorList (n+1) (paletteCrossing q.over q.undo c.sign c.index.val v) := by
  let i := c.index.val
  let pre := List.range i
  let post := List.range' (i+2) ((n+1)-i-2)
  let next := paletteCrossing q.over q.undo c.sign i v
  have split : List.range (n+1) = pre ++ [i,i+1] ++ post :=
    range_split_crossing _ _ (Nat.succ_lt_succ c.index.isLt)
  have width : pre.length = c.index.val := List.length_range
  have unchanged (indices : List Nat) (away : ∀ j ∈ indices, j ≠ i ∧ j ≠ i+1) :
      indices.map next = indices.map v := by
    apply List.map_congr_left
    intro j mem
    simp only [next, paletteCrossing, (away j mem).1, (away j mem).2, ite_false]
  have before (j : Nat) (mem : j ∈ pre) : j ≠ i ∧ j ≠ i+1 := by
    have bound := List.mem_range.mp mem
    exact ⟨by omega,by omega⟩
  have after (j : Nat) (mem : j ∈ post) : j ≠ i ∧ j ≠ i+1 := by
    have bound := (List.mem_range'_1.mp mem).1
    exact ⟨by omega,by omega⟩
  change propagate q [c] (colorList (n+1) v) = colorList (n+1) next
  simp only [colorList, split, List.map_append, List.map_cons, List.append_assoc,
    List.cons_append, List.nil_append]
  rw [BraidColoring.propagate_singleton_at _ _ _ _ _ _ (by simpa only [List.length_map] using width),
    unchanged pre before, unchanged post after]
  cases same : c.sign <;> simp [next, paletteCrossing, crossing, same]

private theorem propagate_paletteWord {α : Type} (q : Quandle α) (w : BraidWord n) (v : Nat → α) :
    propagate q w (colorList (n+1) v) = colorList (n+1) (paletteWord q.over q.undo w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih =>
    rw [show c::w = [c]++w from rfl, BraidColoring.propagate_append, propagate_singleton_palette,
      ih (paletteCrossing q.over q.undo c.sign c.index.val v)]
    rfl

/-- A solution of the based tetrahedral system certifies a nontrivial
closure. -/
theorem not_isUnknot_of_basedTetrahedralSolution {w : BraidWord n}
    (solution : HasBasedTetrahedralSolution w) : ¬ IsUnknot ⟨n,w⟩ := by
  obtain ⟨v,base,⟨j,inside,one⟩,system⟩ := solution
  have fixed (k : Nat) (hk : k < n+1) : tetrahedralWord w v k = v k :=
    (tetrahedralWord_fixed_iff_equation w v k hk).mpr (system k hk)
  apply BraidColoring.not_isUnknot_of_coloring tetrahedralQuandle
  refine ⟨colorList (n+1) v, by simp [colorList], ?_, ?_⟩
  · rw [propagate_paletteWord]
    apply List.map_congr_left
    intro k mem
    exact fixed k (List.mem_range.mp mem)
  · intro a all
    have baseIn : (0 : F4) ∈ colorList (n+1) v :=
      List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ n),base⟩
    have witnessIn : (1 : F4) ∈ colorList (n+1) v :=
      List.mem_map.mpr ⟨j,List.mem_range.mpr inside,one⟩
    rw [all] at baseIn witnessIn
    have equal : (0 : F4) = 1 :=
      (List.eq_of_mem_replicate baseIn).trans (List.eq_of_mem_replicate witnessIn).symm
    exact (by decide +kernel : (0 : F4) ≠ 1) equal

/-- An accepted finite tetrahedral certificate proves the closure is
nontrivial. -/
theorem not_isUnknot_of_tetrahedralCertificate {w : BraidWord n} (v : Fin (n+1) → F4)
    (accepted : checkBasedTetrahedral w v = true) : ¬ IsUnknot ⟨n,w⟩ :=
  not_isUnknot_of_basedTetrahedralSolution ((hasBasedTetrahedralSolution_iff_check w).mpr ⟨v,accepted⟩)

/-- A knot with unit Jones coefficients and an accepted tetrahedral
certificate is a counterexample to Jones unknot detection. -/
theorem counterexample_of_tetrahedralCertificate {w : BraidWord n}
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (v : Fin (n+1) → F4) (accepted : checkBasedTetrahedral w v = true) :
    ∃ b : Braid, IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b :=
  ⟨⟨n,w⟩,knot,unit,not_isUnknot_of_tetrahedralCertificate v accepted⟩

end Jones.TemperleyLiebZero.Tensor.FourSymbols
