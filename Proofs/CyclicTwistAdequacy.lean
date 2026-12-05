import Proofs.AdjacentTwistAdequacy
import Proofs.CircularSmoothingGraph

/-! A same-gap repeat can protect a cap across an arc with no overlapping caps. -/

namespace Jones.CyclicTwistAdequacy

open AdjacentTwistAdequacy ClosureRowEdges DisjointCapSwitch Khovanov.Adequacy SmoothingOrientation

/-- The row of `d` is vertical at the constant state in which `c` has a cap,
or the two crossings use disjoint column pairs. -/
def Clears (c d : Crossing n) : Prop :=
  d.sign ≠ c.sign ∨ c.index.val+1 < d.index.val ∨ d.index.val+1 < c.index.val

/-- A repeat of the crossing in the rest of the cyclic word, with an arc
on at least one side containing only crossings that clear its gap. -/
def HasClearRepeat (c : Crossing n) (rest : BraidWord n) : Prop :=
  ∃ before after : BraidWord n, rest = before ++ c :: after ∧
    ((∀ d ∈ before, Clears c d) ∨ ∀ d ∈ after, Clears c d)

private theorem cycle_count (front back : Rows n) :
    componentCount (front ++ back) = componentCount (back ++ front) := by
  induction front generalizing back with
  | nil => simp
  | cons a front ih =>
    rw [List.cons_append,CircularSmoothingGraph.componentCount_cons_append,List.append_assoc,ih]
    simp [List.append_assoc]

private theorem merge_at_head (i : Fin n) (before after : List (SmoothRow n))
    (clear : (∀ d ∈ before, PassesGap i d) ∨ ∀ d ∈ after, PassesGap i d) :
    componentCount (((i,false) :: (before ++ (i,true) :: after)).map toRouting) + 1 =
      componentCount (((i,true) :: (before ++ (i,true) :: after)).map toRouting) := by
  rcases clear with ahead | behind
  · let rows := (i,true) :: (before ++ (i,true) :: after)
    have witness : rows[before.length+1]? = some (i,true) := by simp [rows]
    refine merge_if_cap_across_interval rows (r := 0) rfl witness (by omega) ?_
    intro k hk between
    have b : 0 < k ∧ k < before.length+1 := by omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have inBefore : r < before.length := by omega
    have range : r < (before ++ (i,true) :: after).length := by simp; omega
    change PassesGap i ((before ++ (i,true) :: after)[r]'range)
    rw [List.getElem_append_left inBefore]
    exact ahead _ (List.getElem_mem inBefore)
  · let rows := (i,true) :: (after ++ (i,true) :: before)
    have chosen : rows[after.length+1]? = some (i,true) := by simp [rows]
    have merge := merge_if_cap_across_interval rows chosen (j := 0) rfl (by omega) (by
      intro k hk between
      have b : 0 < k ∧ k < after.length+1 := by omega
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have inAfter : r < after.length := by omega
      have range : r < (after ++ (i,true) :: before).length := by simp; omega
      change PassesGap i ((after ++ (i,true) :: before)[r]'range)
      rw [List.getElem_append_left inAfter]
      exact behind _ (List.getElem_mem inAfter))
    have rotate (cap : Bool) :
        componentCount (((i,cap) :: (before ++ (i,true) :: after)).map toRouting) =
          componentCount (((i,true) :: (after ++ (i,cap) :: before)).map toRouting) := by
      simpa only [List.map_append,List.map_cons,List.cons_append] using
        cycle_count (((i,cap)::before).map toRouting) (((i,true)::after).map toRouting)
    rw [rotate false,rotate true]
    simpa [rows,Nat.add_comm,List.set_append_right] using merge

private theorem passes_of_clears (base : Bool) (c d : Crossing n)
    (cup : cornerCup base c.sign = true) (clear : Clears c d) :
    PassesGap c.index (d.index,cornerCup base d.sign) := by
  rcases clear with different | far
  · left
    cases base <;> cases hs : c.sign <;> cases ht : d.sign <;> simp_all [cornerCup]
  · exact .inr far

/-- A constant smoothing state is adequate if every cap row admits a
repeat across at least one arc that leaves its two columns vertical. -/
theorem adequate_corner (w : BraidWord n) (uniform : HomogeneousGenerators w) (base : Bool)
    (localCover : ∀ (front : BraidWord n) c (back : BraidWord n), w = front ++ c :: back →
      cornerCup base c.sign = true → HasClearRepeat c (back ++ front)) : IsAdequateAt ⟨n,w⟩ base := by
  apply adequate_corner_of_cap_merges w uniform base
  intro r i atCap
  let smooth := fun c : Crossing n => (c.index,cornerCup base c.sign)
  change (w.map smooth)[r]? = some (i,true) at atCap
  rw [List.getElem?_map] at atCap
  obtain ⟨c,atCrossing,eq⟩ := Option.map_eq_some_iff.mp atCap
  obtain ⟨bound,indexed⟩ := List.getElem?_eq_some_iff.mp atCrossing
  let front := w.take r
  let back := w.drop (r+1)
  have split : w = front ++ c :: back := by
    change w = w.take r ++ c :: w.drop (r+1)
    rw [← indexed,← List.drop_eq_getElem_cons bound,List.take_append_drop]
  have size : (front.map smooth).length = r := by simp [front,Nat.min_eq_left (Nat.le_of_lt bound)]
  have flag : cornerCup base c.sign = true := congrArg Prod.snd eq
  have index : c.index = i := congrArg Prod.fst eq
  obtain ⟨before,after,repeatSplit,clear⟩ := localCover front c back split flag
  have grouped : cornerRows base w = front.map smooth ++ (i,true) :: back.map smooth := by
    change w.map smooth = _
    rw [split,List.map_append,List.map_cons,eq]
  have flipped : (cornerRows base w).set r (i,false) = front.map smooth ++ (i,false) :: back.map smooth := by
    rw [grouped,← size,List.set_append_right _ _ (by omega),Nat.sub_self]
    rfl
  have rotate (cap : Bool) :
      componentCount ((front.map smooth ++ (i,cap) :: back.map smooth).map toRouting) =
        componentCount (((i,cap) :: (back ++ front).map smooth).map toRouting) := by
    simpa only [List.map_append,List.map_cons,List.cons_append] using
      cycle_count ((front.map smooth).map toRouting) ((((i,cap)::back.map smooth)).map toRouting)
  have rest : (back ++ front).map smooth = before.map smooth ++ (i,true) :: after.map smooth := by
    rw [repeatSplit,List.map_append,List.map_cons,eq]
  rw [flipped,grouped,rotate false,rotate true,rest]
  apply merge_at_head
  have mapsPass (part : BraidWord n) (all : ∀ d ∈ part, Clears c d) :
      ∀ row ∈ part.map smooth, PassesGap i row := by
    intro row member
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp member
    rw [← index]
    exact passes_of_clears base c d flag (all d hd)
  exact clear.imp (mapsPass before) (mapsPass after)

end Jones.CyclicTwistAdequacy
