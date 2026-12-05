import Proofs.AdjacentTrace

/-! Projecting to each noncommuting pair determines a braid word up to
commutation. For alternating doubled neighbors, it suffices to read all
first occurrences and then all second occurrences in one common order. -/

namespace Jones.DoubledTwoPass

open SignedArtin SignedBraidStairs OverlapPartition

/-- Crossings at these two gaps use disjoint pairs of strands. -/
def Distant (i j : Fin n) : Prop := i.val+1 < j.val ∨ j.val+1 < i.val

private def keeps (i j : Fin n) (c : Crossing n) : Bool := decide (c.index = i ∨ c.index = j)

/-- The signed subword on a chosen pair of generators. Equal indices give
just the signed subword of that generator. -/
def trace (i j : Fin n) (w : BraidWord n) : BraidWord n := w.filter (keeps i j)

/-- If all signed projections to noncommuting pairs agree, distant Artin
commutations transform one word to the other. -/
theorem artin_of_same_traces (u v : BraidWord n)
    (same : ∀ i j, ¬ Distant i j → trace i j u = trace i j v) : SignedArtin.Equivalent u v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact .refl _
    | cons c tail =>
      have eq := same c.index c.index (by simp [Distant])
      simp [trace,keeps] at eq
  | cons c v ih =>
    have starts : trace c.index c.index u = c :: trace c.index c.index v := by
      simpa [trace,keeps] using same c.index c.index (by simp [Distant])
    obtain ⟨front,back,split,before,_,_⟩ := List.filter_eq_cons_iff.mp starts
    have far (d : Crossing n) (hd : d ∈ front) : Distant d.index c.index := by
      apply Classical.byContradiction
      intro near
      have eq := same d.index c.index near
      simp only [trace,split,List.filter_append,List.filter_cons] at eq
      have yes : keeps d.index c.index c = true := by simp [keeps]
      simp only [yes,ite_true] at eq
      have firstEmpty : front.filter (keeps d.index c.index) = [] := by
        cases h : front.filter (keeps d.index c.index) with
        | nil => rfl
        | cons a tail =>
          simp only [h,List.cons_append,List.cons.injEq] at eq
          have picked : a ∈ front.filter (keeps d.index c.index) := h ▸ List.mem_cons_self
          have inFront : a ∈ front := (List.mem_filter.mp picked).1
          exact (before c (eq.1 ▸ inFront) (by simp [keeps])).elim
      have hd' : d ∈ front.filter (keeps d.index c.index) := List.mem_filter.mpr ⟨hd,by simp [keeps]⟩
      exact List.not_mem_nil (firstEmpty ▸ hd')
    have sameTail (i j : Fin n) (near : ¬ Distant i j) : trace i j (front ++ back) = trace i j v := by
      have eq := same i j near
      by_cases keep : keeps i j c = true
      · have cleared : front.filter (keeps i j) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro d hd retain
          have cPair : c.index = i ∨ c.index = j := of_decide_eq_true keep
          have dPair : d.index = i ∨ d.index = j := of_decide_eq_true retain
          have distance := far d hd
          unfold Distant at distance near
          rcases cPair with h | h <;> rcases dPair with g | g <;> simp only [h,g] at distance <;> omega
        simpa [trace,split,keep,cleared] using eq
      · simpa [trace,split,keep] using eq
    have commute := commute_words front [c] (by
      intro d hd a ha
      rw [List.mem_singleton.mp ha]
      exact far d hd)
    rw [split]
    have bring : SignedArtin.Equivalent (front ++ c :: back) (c :: (front ++ back)) := by
      simpa [List.append_assoc] using commute.context [] back
    exact bring.trans (by simpa using (ih _ sameTail).context [c] [])

/-- The first crossing at each gap, in order of its appearance. -/
def firstPass (w : BraidWord n) : BraidWord n :=
  w.eraseDupsBy fun c d => c.index == d.index

@[simp] private theorem firstPass_nil : firstPass ([] : BraidWord n) = [] := rfl

private theorem firstPass_cons (c : Crossing n) (w : BraidWord n) :
    firstPass (c :: w) = c :: firstPass (w.filter fun d => d.index != c.index) := by
  unfold firstPass
  rw [List.eraseDupsBy_cons]
  congr 2

private theorem filter_firstPass (p : Fin n → Bool) (w : BraidWord n) :
    (firstPass w).filter (p ∘ Crossing.index) = firstPass (w.filter (p ∘ Crossing.index)) := by
  cases w with
  | nil => rfl
  | cons c w =>
    rw [firstPass_cons]
    by_cases keep : p c.index = true
    · simp only [List.filter_cons,Function.comp_apply,keep,ite_true,firstPass_cons,List.cons.injEq,true_and]
      rw [filter_firstPass p (w.filter fun d => d.index != c.index)]
      simp only [List.filter_filter,Bool.and_comm]
    · simp only [List.filter_cons,Function.comp_apply,keep,Bool.false_eq_true,ite_false]
      rw [filter_firstPass p (w.filter fun d => d.index != c.index)]
      congr 1
      simp only [List.filter_filter]
      apply List.filter_congr
      intro d _
      by_cases same : d.index = c.index
      · simp [same,keep]
      · simp [same]
termination_by w.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem firstPass_indices (w : BraidWord n) :
    (firstPass w).map Crossing.index = (w.map Crossing.index).eraseDups := by
  cases w with
  | nil => rfl
  | cons c w =>
    rw [firstPass_cons,List.map_cons,List.map_cons,List.eraseDups_cons,firstPass_indices]
    simp only [List.filter_map,Function.comp_def,bne]
termination_by w.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le ..)

private def lastAt (w : BraidWord n) (c : Crossing n) : Crossing n :=
  ⟨c.index, ((w.filter fun d => d.index == c.index).getLast?.map Crossing.sign).getD c.sign⟩

/-- First occurrences, then last occurrences in the order of the first ones. -/
def twoPass (w : BraidWord n) : BraidWord n := firstPass w ++ (firstPass w).map (lastAt w)

private theorem filter_twoPass (p : Fin n → Bool) (w : BraidWord n) :
    (twoPass w).filter (p ∘ Crossing.index) = twoPass (w.filter (p ∘ Crossing.index)) := by
  have filterLast : (p ∘ Crossing.index) ∘ lastAt w = p ∘ Crossing.index := rfl
  rw [twoPass,twoPass,List.filter_append,List.filter_map,filterLast,filter_firstPass]
  congr 1
  apply List.map_congr_left
  intro c hc
  have member : c.index ∈ (w.filter (p ∘ Crossing.index)).map Crossing.index := by
    have := List.mem_map_of_mem (f := Crossing.index) hc
    rwa [firstPass_indices,List.mem_eraseDups] at this
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp member
  have keep : p c.index = true := by
    rw [← eq]
    exact (List.mem_filter.mp hd).2
  have keptWord : w.filter (fun d => d.index == c.index) =
      (w.filter (p ∘ Crossing.index)).filter (fun d => d.index == c.index) := by
    simp only [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases same : a.index = c.index
    · simp [same,keep]
    · simp [same]
  unfold lastAt
  rw [← keptWord]

private theorem twoPass_pair (a b : Crossing n) (same : b.index = a.index) :
    twoPass [a,b] = [a,b] := by
  cases a
  cases b
  simp only at same
  subst_vars
  simp [twoPass,firstPass_cons,lastAt]

private theorem twoPass_quad (a b c d : Crossing n) (first : c.index = a.index)
    (second : d.index = b.index) (different : a.index ≠ b.index) :
    twoPass [a,b,c,d] = [a,b,c,d] := by
  cases a
  cases b
  cases c
  cases d
  simp only at first second different
  subst_vars
  simp [twoPass,firstPass_cons,lastAt,different,Ne.symm different]

private theorem trace_indices_adjacent (w : BraidWord n) {i j : Fin n} (adjacent : i.val+1 = j.val)
    (alternates : InterleavesAt j.val w) :
    (trace i j w).map Crossing.index = [i,j,i,j] ∨ (trace i j w).map Crossing.index = [j,i,j,i] := by
  have different : i ≠ j := by intro eq; rw [eq] at adjacent; omega
  let names := fun b : Bool => if b then j else i
  have liftBack : (trace i j w).map Crossing.index = ((trace i j w).map fun c => c.index == j).map names := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c member
    have present : c.index = i ∨ c.index = j := of_decide_eq_true (List.mem_filter.mp member).2
    rcases present with h | h <;> simp [h,names,different]
  unfold InterleavesAt at alternates
  rw [adjacentTrace_eq_map_filtered i j adjacent w] at alternates
  change (trace i j w).map (fun c => c.index == j) = [false,true,false,true] ∨
    (trace i j w).map (fun c => c.index == j) = [true,false,true,false] at alternates
  rw [liftBack]
  rcases alternates with eq | eq
  · exact .inl (by simp [eq,names])
  · exact .inr (by simp [eq,names])

private theorem twoPass_of_quad_indices (l : BraidWord n) (i j : Fin n) (different : i ≠ j)
    (indices : l.map Crossing.index = [i,j,i,j]) : twoPass l = l := by
  have size := congrArg List.length indices
  simp only [List.length_map,List.length_cons,List.length_nil] at size
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at size
  all_goals try omega
  have empty : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst tail
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at indices
  obtain ⟨ai,bj,ci,dj⟩ := indices
  exact twoPass_quad a b c d (ci.trans ai.symm) (dj.trans bj.symm) (by rwa [ai,bj])

private theorem twoPass_trace_adjacent (w : BraidWord n) {i j : Fin n} (adjacent : i.val+1 = j.val)
    (alternates : InterleavesAt j.val w) : twoPass (trace i j w) = trace i j w := by
  have different : i ≠ j := by intro eq; rw [eq] at adjacent; omega
  rcases trace_indices_adjacent w adjacent alternates with order | order
  · exact twoPass_of_quad_indices _ i j different order
  · exact twoPass_of_quad_indices _ j i different.symm order

private theorem twoPass_trace_equal (w : BraidWord n) (i : Fin n)
    (twice : (w.map Crossing.index).count i = 2) : twoPass (trace i i w) = trace i i w := by
  let l := trace i i w
  have size : l.length = 2 := by
    rw [List.count_eq_length_filter,List.filter_map] at twice
    simp only [List.length_map] at twice
    rw [← twice]
    unfold l trace
    congr 1
    apply List.filter_congr
    intro c _
    by_cases same : c.index = i <;> simp [keeps,same]
  have all (c : Crossing n) (member : c ∈ l) : c.index = i := by
    simpa [keeps] using (List.mem_filter.mp member).2
  change twoPass l = l
  rcases l with _ | ⟨a, _ | ⟨b,tail⟩⟩ <;> simp only [List.length_cons,List.length_nil] at size
  all_goals try omega
  have empty : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst tail
  exact twoPass_pair a b ((all b (by simp)).trans (all a (by simp)).symm)

/-- The two passes preserve all projections to pairs whose generators
cannot commute. -/
theorem twoPass_same_traces (w : BraidWord n)
    (double : ∀ i : Fin n, (w.map Crossing.index).count i = 2)
    (alternates : ∀ split : Nat, 0 < split ∧ split < n → InterleavesAt split w)
    (i j : Fin n) (near : ¬ Distant i j) : trace i j (twoPass w) = trace i j w := by
  have filter := filter_twoPass (fun k : Fin n => decide (k = i ∨ k = j)) w
  change trace i j (twoPass w) = twoPass (trace i j w) at filter
  rw [filter]
  by_cases same : i = j
  · subst j
    exact twoPass_trace_equal w i (double i)
  have neq : i.val ≠ j.val := fun eq => same (Fin.ext eq)
  unfold Distant at near
  have adjacent : i.val+1 = j.val ∨ j.val+1 = i.val := by omega
  rcases adjacent with forward | backward
  · exact twoPass_trace_adjacent w forward (alternates j.val ⟨by omega,j.isLt⟩)
  · have swapped : trace i j w = trace j i w := by
      apply List.filter_congr
      intro c _
      simp only [keeps,Bool.decide_or,Bool.or_comm]
    rw [swapped]
    exact twoPass_trace_adjacent w backward (alternates i.val ⟨by omega,i.isLt⟩)

/-- Every gap appears once in each pass, in the same index order. The
passes retain the signed crossings and are obtained by distant commutations. -/
theorem two_pass_normal_form (w : BraidWord n)
    (double : ∀ i : Fin n, (w.map Crossing.index).count i = 2)
    (alternates : ∀ split : Nat, 0 < split ∧ split < n → InterleavesAt split w) :
    ∃ first second : BraidWord n, (first.map Crossing.index).Perm (List.finRange n) ∧
      first.map Crossing.index = second.map Crossing.index ∧ (first ++ second).Perm w ∧
      SignedArtin.Equivalent w (first ++ second) := by
  have same := twoPass_same_traces w double alternates
  have perm : (twoPass w).Perm w := by
    apply List.perm_iff_count.mpr
    intro c
    have keep : keeps c.index c.index c = true := by simp [keeps]
    calc
      (twoPass w).count c = (trace c.index c.index (twoPass w)).count c := (List.count_filter keep).symm
      _ = (trace c.index c.index w).count c := by rw [same _ _ (by simp [Distant])]
      _ = w.count c := List.count_filter keep
  refine ⟨firstPass w,(firstPass w).map (lastAt w),?_,?_,perm,?_⟩
  · rw [firstPass_indices]
    apply (List.perm_ext_iff_of_nodup (SparseLaurent.nodup_eraseDups _) (List.nodup_finRange n)).mpr
    intro i
    rw [List.mem_eraseDups]
    exact ⟨fun _ => List.mem_finRange i,fun _ => List.count_pos_iff.mp (by rw [double]; decide)⟩
  · rw [List.map_map]
    rfl
  · exact artin_of_same_traces w (twoPass w) (fun i j near => (same i j near).symm)

/-- Put the given sign at each generator in the specified order. -/
def signedPass (order : List (Fin n)) (sign : Fin n → Sign) : BraidWord n :=
  order.map fun i => ⟨i,sign i⟩

private theorem exists_pass_signs (w : BraidWord n) (distinct : (w.map Crossing.index).Nodup) :
    ∃ sign : Fin n → Sign, w = signedPass (w.map Crossing.index) sign := by
  let sign := fun i : Fin n => ((w.filter fun c => c.index == i).head?.map Crossing.sign).getD .positive
  refine ⟨sign,?_⟩
  unfold signedPass
  rw [List.map_map]
  conv => lhs; rw [← List.map_id w]
  apply List.map_congr_left
  intro c hc
  change c = ⟨c.index,sign c.index⟩
  have count := distinct.count_of_mem (List.mem_map_of_mem hc : c.index ∈ w.map Crossing.index)
  rw [List.count_eq_length_filter,List.filter_map,List.length_map] at count
  obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp count
  have found : c ∈ w.filter (fun d => d.index == c.index) := List.mem_filter.mpr ⟨hc,by simp⟩
  change (w.filter fun d => d.index == c.index) = [d] at hd
  rw [hd] at found
  obtain rfl := List.mem_singleton.mp found
  dsimp only [sign]
  rw [hd]
  cases c
  rfl

/-- Alternating doubled neighbors give two signed passes through a common
permutation of the gaps. The normal form keeps the multiset of crossings. -/
theorem signed_two_pass_normal_form (w : BraidWord n)
    (double : ∀ i : Fin n, (w.map Crossing.index).count i = 2)
    (alternates : ∀ split : Nat, 0 < split ∧ split < n → InterleavesAt split w) :
    ∃ (order : List (Fin n)) (first second : Fin n → Sign), order.Perm (List.finRange n) ∧
      (signedPass order first ++ signedPass order second).Perm w ∧
      SignedArtin.Equivalent w (signedPass order first ++ signedPass order second) := by
  obtain ⟨u,v,cover,indices,perm,move⟩ := two_pass_normal_form w double alternates
  have firstDistinct := cover.nodup_iff.mpr (List.nodup_finRange n)
  have secondDistinct := indices ▸ firstDistinct
  obtain ⟨first,readFirst⟩ := exists_pass_signs u firstDistinct
  obtain ⟨second,readSecond⟩ := exists_pass_signs v secondDistinct
  rw [← indices] at readSecond
  refine ⟨u.map Crossing.index,first,second,cover,?_,?_⟩
  · rwa [← readFirst,← readSecond]
  · rwa [← readFirst,← readSecond]

private theorem trace_signedPass (i j : Fin n) (order : List (Fin n)) (sign : Fin n → Sign) :
    trace i j (signedPass order sign) =
      signedPass (order.filter fun k => decide (k = i ∨ k = j)) sign := by
  unfold trace signedPass
  rw [List.filter_map]
  rfl

/-- For fixed phase signs, the projections of the index order to adjacent
pairs and single gaps suffice to identify the resulting braid. -/
theorem two_pass_equiv_of_order_traces (order other : List (Fin n)) (first second : Fin n → Sign)
    (agrees : ∀ i j, ¬ Distant i j →
      order.filter (fun k => decide (k = i ∨ k = j)) = other.filter (fun k => decide (k = i ∨ k = j))) :
    SignedArtin.Equivalent (signedPass order first ++ signedPass order second)
      (signedPass other first ++ signedPass other second) := by
  apply artin_of_same_traces
  intro i j near
  have append (a b : BraidWord n) : trace i j (a ++ b) = trace i j a ++ trace i j b := List.filter_append _ _
  simp only [append,trace_signedPass,agrees i j near]

end Jones.DoubledTwoPass
