import Proofs.TemperleyLiebCaps
import Proofs.DistantResolution
import Proofs.CircularSmoothingGraph
import Proofs.SmoothingIdentityDiagram
import Proofs.StabilizationSmoothing

/-!
# Circle count by eliminating the rightmost gap of two ascending passes
-/

namespace Jones.TwoPassTrace

open TemperleyLiebCaps StabilizationSmoothing

/-- Routing chosen by a cap flag. -/
def route (flag : Bool) : Routing := if flag then .capCup else .vertical

/-- Append a row at the new rightmost gap, widening all preceding rows. -/
def extendRows (rows : Rows n) (flag : Bool) : Rows (n+1) :=
  rows.map widenRow ++ [(Fin.last n,route flag)]

/-- Core of a pass after dropping its highest index. -/
def lowerBits (f : Fin (n+1) → α) : Fin n → α := fun i => f i.castSucc

/-- The ascending row sequence of one pass. -/
def passRows (bits : Fin n → Bool) : Rows n :=
  (List.finRange n).map fun i => (i,route (bits i))

/-- The ascending pass decomposes at its rightmost row. -/
theorem passRows_extend (bits : Fin (n+1) → Bool) :
    passRows bits = extendRows (passRows (lowerBits bits)) (bits (Fin.last n)) := by
  simp only [passRows,List.finRange_succ_last,extendRows,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rfl

private theorem cycle_count (u v : Rows n) :
    componentCount (u ++ v) = componentCount (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons c u ih =>
    rw [List.cons_append,CircularSmoothingGraph.componentCount_cons_append,List.append_assoc,ih]
    simp [List.append_assoc]

private theorem delete_vertical (front tail : Rows n) (i : Fin n) :
    componentCount (front ++ (i,.vertical) :: tail) = componentCount (front ++ tail) := by
  rw [cycle_count front,List.cons_append,SmoothingBlockReduction.componentCount_vertical_cons,
    cycle_count tail front]

/-- An added vertical row can be deleted in any closure context. -/
theorem extend_vertical_count (front : Rows (n+1)) (tail : Rows n) :
    componentCount (front ++ extendRows tail false) = componentCount (front ++ tail.map widenRow) := by
  simpa only [extendRows,route,Bool.false_eq_true,ite_false,List.append_assoc,List.singleton_append,
    List.append_nil] using delete_vertical (front ++ tail.map widenRow) [] (Fin.last n)

private theorem square_at_end (front : Rows n) (i : Fin n) :
    componentCount (front ++ [cap i,cap i]) = componentCount (front ++ [cap i]) + 1 := by
  rw [cycle_count front [cap i,cap i],cycle_count front [cap i]]
  exact cap_square i front

private theorem sandwich_at_end (front : Rows n) (i j : Fin n) (adjacent : j.val+1 = i.val) :
    componentCount (front ++ [cap i,cap j,cap i]) = componentCount (front ++ [cap i]) := by
  rw [cycle_count front [cap i,cap j,cap i],cycle_count front [cap i]]
  exact cap_sandwich_right i j adjacent front

private theorem slide_cap (front disjoint tail : Rows n) (i : Fin n)
    (apart : ∀ row ∈ disjoint, row.1.val+1 < i.val) :
    componentCount (front ++ cap i :: (disjoint ++ tail)) =
      componentCount (front ++ disjoint ++ cap i :: tail) := by
  induction disjoint generalizing front with
  | nil => simp
  | cons row rest ih =>
    have step := DistantResolution.componentCount_commute front (rest ++ tail) (cap i) row
      (.inr (apart row List.mem_cons_self))
    have next := ih (front ++ [row]) (fun a ha => apart a (List.mem_cons_of_mem _ ha))
    simpa only [List.append_assoc,List.cons_append,List.singleton_append] using step.trans (by
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using next)

/-- When the outer gap has no caps it adds a circle, and when only one
pass has a cap there it adds no circles. -/
theorem right_gap_at_most_one (u v : Rows n) (a b : Bool) (one : a = false ∨ b = false) :
    componentCount (extendRows u a ++ extendRows v b) =
      componentCount (u ++ v) + (if a || b then 0 else 1) := by
  let U := u.map widenRow
  let V := v.map widenRow
  let last := Fin.last n
  cases a <;> cases b
  · have erase := delete_vertical U (V ++ [(last,.vertical)]) last
    have count := componentCount_stabilize_vertical (u ++ v)
    simp only [extendRows,route,Bool.false_eq_true,ite_false,List.append_assoc,List.singleton_append]
    change componentCount (U ++ (last,.vertical) :: (V ++ [(last,.vertical)])) = _
    rw [erase]
    simpa only [List.map_append,List.append_assoc,U,V,last,Bool.false_or,Bool.false_eq_true,ite_false] using count
  · have erase := delete_vertical U (V ++ [cap last]) last
    have count := componentCount_stabilize_capCup (u ++ v)
    simp only [extendRows,route,Bool.false_eq_true,ite_false,Bool.false_or,ite_true,
      List.append_assoc,List.singleton_append,Nat.add_zero]
    change componentCount (U ++ (last,.vertical) :: (V ++ [cap last])) = _
    rw [erase]
    simpa only [List.map_append,List.append_assoc,U,V,last,cap] using count
  · have erase := delete_vertical (U ++ [cap last] ++ V) [] last
    have rotate := cycle_count (U ++ [cap last]) V
    have count := componentCount_stabilize_capCup (v ++ u)
    have countCycle := cycle_count v u
    calc
      componentCount (extendRows u true ++ extendRows v false)
          = componentCount ((U ++ [cap last]) ++ V) := by
            simpa only [extendRows,route,ite_true,Bool.false_eq_true,ite_false,
              List.append_assoc,List.cons_append,List.append_nil,U,V,last,cap] using erase
      _ = componentCount (V ++ U ++ [cap last]) := by
        simpa only [List.append_assoc] using rotate
      _ = componentCount (v ++ u) := by
        simpa only [List.map_append,V,U,last,cap] using count
      _ = componentCount (u ++ v) + (if true || false then 0 else 1) := by simpa using countCycle
  · simp at one

/-- Two caps at the only gap give two circles. -/
theorem right_gap_two_caps_base :
    componentCount (extendRows ([] : Rows 0) true ++ extendRows [] true) = 2 := by decide +kernel

/-- Eliminate two rightmost caps when the second pass has an inner
rightmost row. An inner cap is deleted. An inner vertical row
leaves one extra circle. -/
theorem right_gap_two_caps (u : Rows (n+1)) (v : Rows n) (inner : Bool) :
    componentCount (extendRows u true ++ extendRows (extendRows v inner) true) =
      componentCount (u ++ v.map widenRow) + (if inner then 0 else 1) := by
  let i := Fin.last (n+1)
  let j := (Fin.last n).castSucc
  let U := u.map widenRow
  let V := (v.map widenRow).map widenRow
  let mid : Fin (n+2) × Routing := (j,route inner)
  have last : (extendRows v inner).map widenRow = V ++ [mid] := by
    simp [extendRows,List.map_append,V,mid,widenRow,j]
  have far (r : Fin (n+2) × Routing) (hr : r ∈ V) : r.1.val+1 < i.val := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    have bound := y.1.isLt
    change y.1.val+1 < n+1
    omega
  have move := slide_cap U V [mid,cap i] i far
  have base := componentCount_stabilize_capCup (u ++ v.map widenRow)
  change componentCount ((U ++ [cap i]) ++ ((extendRows v inner).map widenRow ++ [cap i])) = _
  rw [last]
  have arranged : componentCount ((U ++ [cap i]) ++ ((V ++ [mid]) ++ [cap i])) =
      componentCount ((U ++ V) ++ [cap i,mid,cap i]) := by
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using move
  rw [arranged]
  cases inner
  · have erase := delete_vertical (U ++ V ++ [cap i]) [cap i] j
    have square := square_at_end (U ++ V) i
    change componentCount ((U ++ V) ++ [cap i,(j,.vertical),cap i]) = _
    calc
      _ = componentCount ((U ++ V) ++ [cap i,cap i]) := by
        simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using erase
      _ = componentCount ((U ++ V) ++ [cap i])+1 := square
      _ = _ := by simpa only [List.map_append,U,V,i,cap,Bool.false_eq_true,ite_false] using congrArg (·+1) base
  · rw [show mid = cap j from rfl, sandwich_at_end (U ++ V) i j rfl]
    simpa only [List.map_append,U,V,i,cap,ite_true,Nat.add_zero] using base

end Jones.TwoPassTrace
