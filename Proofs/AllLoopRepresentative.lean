import Proofs.AllLoopSingletonFactors
import Proofs.SmoothingIdentityDiagram

/-! Make a corner connected by inserting cancelling pairs at separated columns. -/

namespace Jones.Khovanov.Adequacy

open ClosureRowEdges ComponentGraph ResolutionComponents
open ConcreteCube SmoothingOrientation
open SmoothingBlockReduction (lowerRow lowerRow_connected_iff componentCount_vertical_cons)

private theorem exists_separated_adjacent (rs : Rows n) (wide : 2 ≤ n)
    (many : componentCount rs ≠ 1) :
    ∃ r ≤ rs.length, ∃ i : Fin n, ¬ Connected (closedEdges rs) (r,i.val) (r,i.val + 1) := by
  apply Classical.byContradiction
  intro missing
  have adjacent (r : Nat) (hr : r ≤ rs.length) (i : Fin n) :
      Connected (closedEdges rs) (r,i.val) (r,i.val + 1) :=
    Classical.byContradiction fun separate => missing ⟨r, hr, i, separate⟩
  have across (r : Nat) (hr : r ≤ rs.length) (c : Nat) (hc : c ≤ n) :
      Connected (closedEdges rs) (r,0) (r,c) := by
    induction c with
    | zero => exact .refl _
    | succ c ih =>
      exact (ih (by omega)).trans (adjacent r hr ⟨c, by omega⟩)
  have down (r : Nat) (hr : r ≤ rs.length) : Connected (closedEdges rs) (0,0) (r,0) := by
    induction r with
    | zero => exact .refl _
    | succ r ih =>
      have lt : r < rs.length := by omega
      let i := rs[r].1
      let c := if i.val = 0 then n else 0
      have inside : c ≤ n := by
        dsimp [c]
        split <;> omega
      have off : c ≠ i.val ∧ c ≠ i.val + 1 := by
        by_cases hi : i.val = 0
        · simp [c, hi]
          omega
        · simp [c, hi]
          omega
      have throughPath : Connected (closedEdges rs) (r,c) (r+1,c) :=
        .edge (has_row_edge _ lt ((row_mem_iff _ _ _).mpr (.inr ⟨c, inside, off.1, off.2, rfl⟩)))
      exact (ih (by omega)).trans ((across r (by omega) c inside).trans
        (throughPath.trans (across (r + 1) hr c inside).symm))
  apply many
  apply componentCount_eq_one_of_connected_to_mark
  intro v hv
  obtain ⟨r,c⟩ := v
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
  exact (down r hr).trans (across r hr c hc)

private theorem separated_at_top_after_cycle (word : BraidWord n) (base : Bool) (i : Fin n)
    (r : Nat) (hr : r ≤ word.length)
    (separate : ¬ Connected (closedEdges (cornerRows word base)) (r,i.val) (r,i.val+1)) :
    ∃ top : BraidWord n, MarkovEquivalent ⟨n,word⟩ ⟨n,top⟩ ∧
      componentCount (cornerRows top base) = componentCount (cornerRows word base) ∧
      ¬ Connected (closedEdges (cornerRows top base)) (0,i.val) (0,i.val+1) := by
  by_cases bottom : r = word.length
  · subst r
    have length := cornerRows_length word base
    have left := Connected.edge (has_closure (cornerRows word base) (c := i.val) (by omega))
    have right := Connected.edge (has_closure (cornerRows word base) (c := i.val + 1) (by omega))
    rw [length] at left right
    exact ⟨word, .refl _, rfl, fun path => separate (left.trans (path.trans right.symm))⟩
  cases r with
  | zero => exact ⟨word, .refl _, rfl, separate⟩
  | succ r =>
    cases word with
    | nil => simp at hr
    | cons c tail =>
      let s := smoothingRow base c
      let rest := cornerRows tail base
      have fromRows : cornerRows (c :: tail) base = s :: rest := by simp [cornerRows_map, s, rest]
      have toRows : cornerRows (tail ++ [c]) base = rest ++ [s] := by simp [cornerRows_map, s, rest]
      have inner : r + 1 < rest.length + 1 := by
        simp only [rest, cornerRows_length, List.length_cons] at *
        omega
      have leftValid : (r+1,i.val) ∈ closedVertices n (rest.length + 1) :=
        mem_closedVertices.mpr ⟨Nat.le_of_lt inner, by have := i.isLt; omega⟩
      have rightValid : (r+1,i.val+1) ∈ closedVertices n (rest.length + 1) :=
        mem_closedVertices.mpr ⟨Nat.le_of_lt inner, by have := i.isLt; omega⟩
      have after : ¬ Connected (closedEdges (cornerRows (tail ++ [c]) base)) (r,i.val) (r,i.val+1) := by
        rw [toRows]
        have paths := CircularSmoothingGraph.afterCut_connected_iff s rest leftValid rightValid
        rw [CircularSmoothingGraph.afterCut_inner_succ inner, CircularSmoothingGraph.afterCut_inner_succ inner] at paths
        rw [fromRows] at separate
        exact fun path => separate (paths.mp path)
      have lower : r ≤ tail.length := by
        simpa [rest] using Nat.le_of_lt (Nat.lt_of_succ_lt_succ inner)
      have bound : r ≤ (tail ++ [c]).length := by simp; omega
      obtain ⟨top, move, count, sep⟩ := separated_at_top_after_cycle (tail ++ [c]) base i r bound after
      have cycle : MarkovEquivalent ⟨n, c :: tail⟩ ⟨n, tail ++ [c]⟩ := .step (.cycle [c] tail)
      have same := (CircularSmoothingGraph.componentCount_cons_append s rest).symm
      rw [← fromRows, ← toRows] at same
      exact ⟨top, cycle.trans move, count.trans same, sep⟩
termination_by r

private theorem insert_pair_merges (word : BraidWord n) (base : Bool) (i : Fin n)
    (separate : ¬ Connected (closedEdges (cornerRows word base)) (0,i.val) (0,i.val+1)) :
    ∃ less : BraidWord n, MarkovEquivalent ⟨n,word⟩ ⟨n,less⟩ ∧
      componentCount (cornerRows less base) + 1 = componentCount (cornerRows word base) := by
  let s : Sign := if base then .positive else .negative
  let first : Crossing n := ⟨i,s⟩
  let second : Crossing n := ⟨i,s.flip⟩
  let smooth := orientedRows word (fun _ => base)
  let before := (i,false) :: (i,false) :: smooth
  let rs := cornerRows word base
  have context : before.map toRouting = (i,.vertical) :: (i,.vertical) :: rs := rfl
  have disconnected : ¬ Connected (BraidSaddleConnectivity.graph before) (0,i.val) (1,i.val+1) := by
    change ¬ Connected (closedEdges (before.map toRouting)) (0,i.val) (1,i.val+1)
    rw [context]
    intro path
    have a := (lowerRow_connected_iff i ((i,.vertical) :: rs)
      (by simp [mem_closedVertices] : (0,i.val) ∈ closedVertices n (((i,.vertical) :: rs).length + 1))
      (by simp [mem_closedVertices]; omega : (1,i.val+1) ∈ closedVertices n (((i,.vertical) :: rs).length + 1))).mp path
    have a' : Connected (closedEdges ((i,.vertical) :: rs)) (0,i.val) (0,i.val+1) := a
    have b := (lowerRow_connected_iff i rs
      (by simp [mem_closedVertices] : (0,i.val) ∈ closedVertices n (rs.length + 1))
      (by simp [mem_closedVertices]; omega : (0,i.val+1) ∈ closedVertices n (rs.length + 1))).mp a'
    exact separate b
  have merge := (BraidSaddleConnectivity.switch_merges_iff_separate before
    (r := 0) (i := i) (p := false) rfl).mpr disconnected
  have after : (before.set 0 (i,!false)).map toRouting =
      cornerRows (first :: second :: word) base := by
    rw [cornerRows_map, List.map_cons, List.map_cons, ← cornerRows_map]
    cases base <;> rfl
  rw [after, context, componentCount_vertical_cons, componentCount_vertical_cons] at merge
  have cancel : BraidStep (first :: second :: word) word := by
    simpa only [List.nil_append, List.cons_append] using (BraidStep.cancel i s).context [] word
  exact ⟨first :: second :: word, (MarkovEquivalent.step (.artin cancel)).symm, merge⟩

private theorem one_circle_at_width (word : BraidWord n) (base : Bool) (wide : 2 ≤ n) :
    ∃ connected : BraidWord n, MarkovEquivalent ⟨n,word⟩ ⟨n,connected⟩ ∧
      componentCount (cornerRows connected base) = 1 := by
  by_cases single : componentCount (cornerRows word base) = 1
  · exact ⟨word, .refl _, single⟩
  · obtain ⟨r, hr, i, separate⟩ := exists_separated_adjacent (cornerRows word base) wide single
    rw [cornerRows_length] at hr
    obtain ⟨top, cycle, count, atTop⟩ := separated_at_top_after_cycle word base i r hr separate
    obtain ⟨less, insert, merge⟩ := insert_pair_merges top base i atTop
    obtain ⟨connected, finish, single⟩ := one_circle_at_width less base wide
    exact ⟨connected, cycle.trans (insert.trans finish), single⟩
termination_by componentCount (cornerRows word base)
decreasing_by omega

/-- Every braid has a Markov-equivalent presentation with an all-loop
corner at either prescribed smoothing. Stabilization is needed only
to bring the initial braid to three strands. -/
theorem all_loop_markov_representative (b : Braid) (base : Bool) :
    ∃ small : Braid, MarkovEquivalent b small ∧ small.gaps = max b.gaps 2 ∧
      ∀ j : Fin small.word.length, CornerLoop small base j := by
  have room : ∃ wide : Braid, MarkovEquivalent b wide ∧ wide.gaps = max b.gaps 2 := by
    by_cases wide : 2 ≤ b.gaps
    · exact ⟨b, .refl b, (Nat.max_eq_left wide).symm⟩
    · let middle := b.word.map Crossing.widen ++ [⟨Fin.last b.gaps,.positive⟩]
      have first : MarkovEquivalent b ⟨b.gaps+1,middle⟩ := .step (.stabilize b.word .positive)
      by_cases enough : 2 ≤ b.gaps + 1
      · refine ⟨⟨b.gaps+1,middle⟩, first, ?_⟩
        change b.gaps + 1 = max b.gaps 2
        omega
      · let last := middle.map Crossing.widen ++ [⟨Fin.last (b.gaps+1),.positive⟩]
        have second : MarkovEquivalent ⟨b.gaps+1,middle⟩ ⟨b.gaps+1+1,last⟩ := .step (.stabilize middle .positive)
        refine ⟨⟨b.gaps+1+1,last⟩, first.trans second, ?_⟩
        change b.gaps + 1 + 1 = max b.gaps 2
        omega
  obtain ⟨wide, stabilize, width⟩ := room
  obtain ⟨word, move, connected⟩ := one_circle_at_width wide.word base (by omega)
  exact ⟨⟨wide.gaps,word⟩, stabilize.trans move, width,
    all_corner_loops_of_circleCount_eq_one ⟨wide.gaps,word⟩ base connected⟩

/-- The Jones unknot challenge reduces to the words with a prescribed
all-loop corner and at least two crossings at every generator. -/
theorem jones_detection_iff_all_loop_repeated (base : Bool) :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient → IsUnknot b) ↔
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      (∀ j : Fin b.word.length, CornerLoop b base j) →
      (∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2) → IsUnknot b) := by
  constructor
  · exact fun detects b knot unit _ _ => detects b knot unit
  · intro detects b knot unit
    obtain ⟨wide, move, _, allLoops⟩ := all_loop_markov_representative b base
    have wideKnot := SingletonCut.isKnot_of_markov move knot
    obtain ⟨core, reduce, coreKnot, _, _, coreLoops, multiple⟩ :=
      all_loop_representative_without_singletons wide base wideKnot allLoops
    have equiv := move.trans reduce
    have coreUnit := (jonesCoefficient_markov equiv).symm.trans unit
    exact equiv.trans (detects core coreKnot coreUnit coreLoops multiple)

end Jones.Khovanov.Adequacy
