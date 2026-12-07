import Proofs.AdjacentProjection
import Proofs.AdjacentTrace

/-!
# Two passes for interleaved doubled braid words

Each pass contains one crossing at every generator. The signs in the
two passes may differ. The passes can use the same generator order.
-/

namespace Jones.AdjacentProjection

open OverlapPartition SignedArtin

local infix:50 " ≈ₐ " => Equivalent

/-- At each index, the last crossing belongs to the second pass.
Earlier crossings belong to the first pass. -/
private def passes : BraidWord n → BraidWord n × BraidWord n
  | [] => ([],[])
  | c :: tail =>
    let p := passes tail
    if c.index ∈ tail.map Crossing.index then (c :: p.1,p.2) else (p.1,c :: p.2)

private theorem passes_filter (keep : Fin n → Bool) (w : BraidWord n) :
    passes (w.filter fun c => keep c.index) =
      ((passes w).1.filter fun c => keep c.index, (passes w).2.filter fun c => keep c.index) := by
  induction w with
  | nil => rfl
  | cons c tail ih =>
    by_cases keepC : keep c.index = true
    · have kept : c.index ∈ ((tail.filter fun d => keep d.index).map Crossing.index) ↔
          c.index ∈ tail.map Crossing.index := by
        constructor
        · intro h
          obtain ⟨d,mem,idx⟩ := List.mem_map.mp h
          exact List.mem_map.mpr ⟨d,(List.mem_filter.mp mem).1,idx⟩
        · intro h
          obtain ⟨d,mem,idx⟩ := List.mem_map.mp h
          exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨mem, by simpa only [idx] using keepC⟩,idx⟩
      by_cases existsLater : c.index ∈ tail.map Crossing.index <;>
        simp [keepC,passes,ih,kept,existsLater]
    · have drops : keep c.index = false := Bool.eq_false_iff.mpr keepC
      by_cases existsLater : c.index ∈ tail.map Crossing.index <;>
        simp [drops,passes,ih,existsLater]

private theorem passes_project (i j : Fin n) (w : BraidWord n) :
    passes (project i j w) = (project i j (passes w).1,project i j (passes w).2) :=
  passes_filter (fun k => decide (k = i ∨ k = j)) w

private theorem project_indices (i j : Fin n) (w : BraidWord n) :
    (project i j w).map Crossing.index =
      (w.map Crossing.index).filter (fun k => decide (k = i ∨ k = j)) := by
  rw [List.filter_map]
  rfl

private theorem length_project_single (i : Fin n) (w : BraidWord n) :
    (project i i w).length = (w.map Crossing.index).count i := by
  rw [List.count_eq_length_filter, ← List.length_map (f := Crossing.index) (as := project i i w),
    project_indices]
  apply congrArg List.length
  apply List.filter_congr
  intro k _
  by_cases eq : k = i
  · simp [eq]
  · rw [beq_eq_false_iff_ne.mpr eq]
    simp [eq]

private theorem two_occurrences (w : BraidWord n) (i : Fin n)
    (double : (w.map Crossing.index).count i = 2) :
    ∃ a b : Crossing n, a.index = i ∧ b.index = i ∧ project i i w = [a,b] ∧
      project i i (passes w).1 = [a] ∧ project i i (passes w).2 = [b] := by
  have length := (length_project_single i w).trans double
  generalize eq : project i i w = only at length
  rcases only with _ | ⟨a, _ | ⟨b,rest⟩⟩ <;> simp only [List.length_cons,List.length_nil] at length
  all_goals try omega
  have empty : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst rest
  have ia := ((mem_project ..).mp (eq ▸ List.mem_cons_self (a := a) (l := [b]))).2
  have ib := ((mem_project ..).mp (eq ▸ List.mem_cons_of_mem a (List.mem_cons_self (a := b)))).2
  have sameA := ia.elim id id
  have sameB := ib.elim id id
  have split := passes_project i i w
  rw [eq] at split
  have parts : passes [a,b] = ([a],[b]) := by simp [passes,sameA,sameB]
  rw [parts] at split
  exact ⟨a,b,sameA,sameB,rfl,(congrArg Prod.fst split).symm,(congrArg Prod.snd split).symm⟩

private theorem passes_four (a b c d : Crossing n)
    (ac : a.index = c.index) (bd : b.index = d.index) (ab : a.index ≠ b.index) :
    passes [a,b,c,d] = ([a,b],[c,d]) := by
  have cd : c.index ≠ d.index := fun h => ab (ac.trans (h.trans bd.symm))
  simp [passes,ac,bd,cd,Ne.symm cd]

private theorem interleaved_shape (w : BraidWord n) (i j : Fin n)
    (edge : i.val+1 = j.val) (inter : InterleavesAt j.val w) :
    ∃ a b c d : Crossing n, project i j w = [a,b,c,d] ∧
      a.index = c.index ∧ b.index = d.index ∧ a.index ≠ b.index := by
  obtain ⟨first,eq⟩ : ∃ start : Bool, adjacentTrace j.val w = [start,!start,start,!start] := by
    rcases inter with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  rw [adjacentTrace_eq_filter_map i j edge w] at eq
  change (project i j w).map (fun c => c.index == j) = [first,!first,first,!first] at eq
  obtain ⟨a,rest,ha,fa,r₁⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨b,rest,rfl,fb,r₂⟩ := List.map_eq_cons_iff.mp r₁
  obtain ⟨c,rest,rfl,fc,r₃⟩ := List.map_eq_cons_iff.mp r₂
  obtain ⟨d,rest,rfl,fd,empty⟩ := List.map_eq_cons_iff.mp r₃
  have nil : rest = [] := List.map_eq_nil_iff.mp empty
  subst rest
  have member (x : Crossing n) (hx : x ∈ [a,b,c,d]) : x.index = i ∨ x.index = j :=
    ((mem_project ..).mp (by rwa [ha])).2
  have index_eq (x y : Crossing n) (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d])
      (flag : (x.index == j) = (y.index == j)) : x.index = y.index := by
    rcases member x hx with hi | hj <;> rcases member y hy with hi' | hj' <;>
      simp_all [beq_iff_eq]
  refine ⟨a,b,c,d,ha,?_,?_,?_⟩
  · exact index_eq a c (by simp) (by simp) (fa.trans fc.symm)
  · exact index_eq b d (by simp) (by simp) (fb.trans fd.symm)
  · intro same
    have impossible := fa.symm.trans (congrArg (fun k : Fin n => k == j) same |>.trans fb)
    cases first <;> contradiction

private theorem adjacent_pass_data (w : BraidWord n) (i j : Fin n)
    (edge : i.val+1 = j.val) (inter : InterleavesAt j.val w) :
    project i j w = project i j (passes w).1 ++ project i j (passes w).2 ∧
      (project i j (passes w).1).map Crossing.index = (project i j (passes w).2).map Crossing.index := by
  obtain ⟨a,b,c,d,projected,ac,bd,ab⟩ := interleaved_shape w i j edge inter
  have pass := passes_project i j w
  rw [projected,passes_four a b c d ac bd ab] at pass
  have first : project i j (passes w).1 = [a,b] := (Prod.mk.inj pass).1.symm
  have last : project i j (passes w).2 = [c,d] := (Prod.mk.inj pass).2.symm
  rw [projected,first,last]
  exact ⟨rfl,by simp [ac,bd]⟩

private theorem pass_data (w : BraidWord n)
    (double : ∀ i : Fin n, (w.map Crossing.index).count i = 2)
    (inter : ∀ split : Nat, 0 < split ∧ split < n → InterleavesAt split w)
    (i j : Fin n) (near : Near i j) :
    project i j w = project i j (passes w).1 ++ project i j (passes w).2 ∧
      (project i j (passes w).1).map Crossing.index = (project i j (passes w).2).map Crossing.index := by
  unfold Near at near
  have casesIndex : i = j ∨ i.val+1 = j.val ∨ j.val+1 = i.val := by
    by_cases same : i.val = j.val
    · exact .inl (Fin.ext same)
    · exact .inr (by omega)
  rcases casesIndex with rfl | edge | edge
  · obtain ⟨a,b,ha,hb,h,first,second⟩ := two_occurrences w i (double i)
    simp [h,first,second,ha,hb]
  · exact adjacent_pass_data w i j edge (inter j.val ⟨by omega,j.isLt⟩)
  · rw [project_symm i j w, project_symm i j (passes w).1, project_symm i j (passes w).2]
    exact adjacent_pass_data w j i edge (inter i.val ⟨by omega,i.isLt⟩)

/-- Assign a sign to each index of an ordered list of generators. -/
def signedWord (signs : Fin n → Sign) (order : List (Fin n)) : BraidWord n :=
  order.map fun i => ⟨i,signs i⟩

@[simp] theorem signedWord_indices (signs : Fin n → Sign) (order : List (Fin n)) :
    (signedWord signs order).map Crossing.index = order := by
  simp [signedWord,List.map_map,Function.comp_def]

/-- Projecting a signed order keeps the signs on the retained indices. -/
theorem project_signedWord (i j : Fin n) (signs : Fin n → Sign) (order : List (Fin n)) :
    project i j (signedWord signs order) =
      signedWord signs (order.filter (fun k => decide (k = i ∨ k = j))) :=
  List.filter_map ..

private def signAt (w : BraidWord n) (i : Fin n) : Sign :=
  match project i i w with
  | [] => .positive
  | c :: _ => c.sign

private theorem recover_signs (w : BraidWord n)
    (unique : ∀ i : Fin n, ∃ c : Crossing n, project i i w = [c]) :
    signedWord (signAt w) (w.map Crossing.index) = w := by
  rw [signedWord,List.map_map]
  conv => rhs; rw [← List.map_id w]
  apply List.map_congr_left
  intro c hc
  obtain ⟨d,eq⟩ := unique c.index
  have present : c ∈ project c.index c.index w := (mem_project ..).mpr ⟨hc,.inl rfl⟩
  have same : c = d := List.mem_singleton.mp (eq ▸ present)
  subst d
  change ⟨c.index, signAt w c.index⟩ = c
  simp [signAt,eq]

/-- An interleaved doubled word has two signed passes through a common
generator order. Each pass has one occurrence per index. The resulting
word has the same signed projections and is obtained by distant
commutations. -/
theorem interleaved_two_passes (w : BraidWord n)
    (double : ∀ i : Fin n, (w.map Crossing.index).count i = 2)
    (inter : ∀ split : Nat, 0 < split ∧ split < n → InterleavesAt split w) :
    ∃ (order : List (Fin n)) (first last : Fin n → Sign),
      let normal := signedWord first order ++ signedWord last order
      (∀ i : Fin n, order.count i = 1) ∧
        (∀ i j : Fin n, Near i j → project i j w = project i j normal) ∧ w ≈ₐ normal := by
  let front := (passes w).1
  let back := (passes w).2
  let order := front.map Crossing.index
  have orderCount (i : Fin n) : order.count i = 1 := by
    obtain ⟨a,b,_,_,_,ha,hb⟩ := two_occurrences w i (double i)
    exact (length_project_single i front).symm.trans (congrArg List.length ha)
  have signedFront : signedWord (signAt front) order = front :=
    recover_signs front (by
      intro i
      obtain ⟨a,b,_,_,_,ha,_⟩ := two_occurrences w i (double i)
      exact ⟨a,ha⟩)
  have signedBack : signedWord (signAt back) (back.map Crossing.index) = back :=
    recover_signs back (by
      intro i
      obtain ⟨a,b,_,_,_,_,hb⟩ := two_occurrences w i (double i)
      exact ⟨b,hb⟩)
  have alignment (i j : Fin n) (near : Near i j) :
      project i j (signedWord (signAt back) order) = project i j back := by
    have same := (pass_data w double inter i j near).2
    change (project i j front).map Crossing.index = (project i j back).map Crossing.index at same
    rw [project_indices,project_indices] at same
    change project i j (signedWord (signAt back) (front.map Crossing.index)) = _
    rw [project_signedWord,same,← project_signedWord,signedBack]
  refine ⟨order,signAt front,signAt back,orderCount,?_,?_⟩
  · intro i j near
    rw [project_append,signedFront,alignment i j near]
    exact (pass_data w double inter i j near).1
  · apply equivalent_of_projections
    intro i j near
    rw [project_append,signedFront,alignment i j near]
    exact (pass_data w double inter i j near).1

end Jones.AdjacentProjection
