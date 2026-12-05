import Proofs.CoxeterBraidReduction
import Proofs.CircularSmoothingGraph
import Proofs.SmoothingIdentityDiagram
import Proofs.StabilizationSmoothing

/-! Component counts for adjacent-transposition words and their closures. -/

namespace Jones

open CircularSmoothingGraph (componentCount_cons_append)
open SmoothingBlockReduction (componentCount_vertical_cons)
open StabilizationSmoothing

theorem componentCount_cycle (u v : Rows n) : componentCount (u ++ v) = componentCount (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons row u ih =>
    rw [List.cons_append,componentCount_cons_append,List.append_assoc,ih]
    simp [List.append_assoc]

/-- Widening a smoothing without a new crossing adds a separate circle. -/
theorem componentCount_widen (rows : Rows n) :
    componentCount (rows.map widenRow) = componentCount rows + 1 := by
  rw [← componentCount_stabilize_vertical,← componentCount_cons_append,componentCount_vertical_cons]

namespace CoxeterBraid

open ClosurePermutation

def positiveWord (w : Word n) : BraidWord n := w.map fun i => ⟨i,.positive⟩

def closureCount (w : Word n) : Nat := componentCount (w.map fun i => (i,.crossed))

theorem closureCount_eq_cycleCount (w : Word n) : closureCount w = cycleCount w := by
  simpa [closureCount,positiveWord,List.map_map,Function.comp_def] using
    componentCount_eq_cycleCount (positiveWord w)

theorem closureCount_equiv {u v : Word n} (move : Equivalent u v) : closureCount u = closureCount v := by
  rw [closureCount_eq_cycleCount,closureCount_eq_cycleCount]
  exact cycleCount_eq_of_follow_eq move.follow_eq

theorem closureCount_cycle (u v : Word n) : closureCount (u ++ v) = closureCount (v ++ u) := by
  simp only [closureCount,List.map_append,componentCount_cycle]

theorem closureCount_unused (w : Word n) : closureCount (w.map Fin.castSucc) = closureCount w + 1 := by
  simpa only [closureCount,List.map_map,Function.comp_def,widenRow] using
    componentCount_widen (w.map fun i => (i,.crossed))

theorem closureCount_once (w : Word n) : closureCount (w.map Fin.castSucc ++ [Fin.last n]) = closureCount w := by
  simpa only [closureCount,List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,widenRow] using
    componentCount_stabilize_crossed (w.map fun i => (i,.crossed))

theorem closureCount_positive (w : Word n) : 0 < closureCount w :=
  closureCount_eq_cycleCount w ▸ cycleCount_positive w

theorem isKnot_iff_closureCount (b : Braid) : IsKnot b ↔ closureCount (b.word.map Crossing.index) = 1 := by
  simp only [IsKnot,closureCount,List.map_map,Function.comp_def]

private theorem artin_indices {u v : BraidWord n} (move : BraidStep u v) :
    Equivalent (u.map Crossing.index) (v.map Crossing.index) := by
  induction move with
  | cancel i _ => exact .square i
  | commute i j h => exact .commute i j h
  | braid i j h => exact .braid i j h
  | context front back _ ih =>
    simpa only [List.map_append] using (ih.context (front.map Crossing.index) (back.map Crossing.index))

theorem closureCount_markov {a b : Braid} (move : MarkovEquivalent a b) :
    closureCount (a.word.map Crossing.index) = closureCount (b.word.map Crossing.index) := by
  induction move with
  | step step =>
    cases step with
    | artin h => exact closureCount_equiv (artin_indices h)
    | cycle u v => simpa only [List.map_append] using closureCount_cycle (u.map Crossing.index) (v.map Crossing.index)
    | stabilize w _ =>
      simpa only [List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,Crossing.widen] using
        (closureCount_once (w.map Crossing.index)).symm
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- Deleting a crossing from a knot braid gives two closure components. -/
theorem closureCount_delete_crossing (front back : BraidWord n) (c : Crossing n)
    (knot : IsKnot ⟨n,front ++ c :: back⟩) :
    closureCount ((front ++ back).map Crossing.index) = 2 := by
  have single := (isKnot_iff_closureCount _).mp knot
  simp only [List.map_append,List.map_cons] at single ⊢
  rw [closureCount_cycle (front.map Crossing.index) (c.index :: back.map Crossing.index)] at single
  rw [closureCount_cycle (front.map Crossing.index) (back.map Crossing.index)]
  let remainder := back.map Crossing.index ++ front.map Crossing.index
  have one : closureCount (c.index :: remainder) = 1 := single
  have changes := cycleCount_cons_changes_one c.index remainder
  rw [← closureCount_eq_cycleCount,← closureCount_eq_cycleCount,one] at changes
  have pos := closureCount_positive remainder
  change closureCount remainder = 2
  omega

end CoxeterBraid
end Jones
