import Proofs.GaussBraidClosure
import Proofs.CyclicAdjacency

/-! Trace a strand through a braid interval and relate consecutive
strand passages to the closure orbit. -/

namespace Jones.GaussReidemeister

open ClosurePermutation CyclicAdjacency

def followRows (rows : List (Crossing n × Nat)) (column : Nat) : Nat :=
  follow (rows.map fun row => row.1.index) column

theorem followRows_append (front back : List (Crossing n × Nat)) (x : Nat) :
    followRows (front ++ back) x = followRows back (followRows front x) := by
  simp [followRows,follow,List.foldl_append]

theorem strandVisits_append (front back : List (Crossing n × Nat)) (x : Nat) :
    strandVisits (front ++ back) x = strandVisits front x ++ strandVisits back (followRows front x) := by
  induction front generalizing x with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.cons_append,strandVisits,ih,List.append_assoc]
    rfl

private theorem swap_of_untouched (row : Crossing n) (x : Nat) (untouched : ¬ touchesColumn row x) :
    swap row.index.val x = x := by
  simp only [touchesColumn,not_or] at untouched
  simp [swap,untouched.1,untouched.2]

theorem untouched_of_no_visits (rows : List (Crossing n × Nat)) (x : Nat)
    (empty : strandVisits rows x = []) : ∀ row ∈ rows, ¬ touchesColumn row.1 x := by
  induction rows generalizing x with
  | nil => simp
  | cons row rest ih =>
    rw [strandVisits,List.append_eq_nil_iff] at empty
    have untouched := (visitAt_eq_nil_iff row x).mp empty.1
    rw [swap_of_untouched row.1 x untouched] at empty
    exact fun next included => (List.mem_cons.mp included).elim (fun eq => eq ▸ untouched) (ih x empty.2 next)

theorem followRows_of_no_visits (rows : List (Crossing n × Nat)) (x : Nat)
    (empty : strandVisits rows x = []) : followRows rows x = x := by
  induction rows generalizing x with
  | nil => rfl
  | cons row rest ih =>
    rw [strandVisits,List.append_eq_nil_iff] at empty
    have untouched := (visitAt_eq_nil_iff row x).mp empty.1
    change followRows rest (swap row.1.index.val x) = x
    rw [swap_of_untouched row.1 x untouched] at empty ⊢
    exact ih x empty.2

theorem strandVisits_labels (rows : List (Crossing n × Nat)) (x : Nat) :
    ((strandVisits rows x).map Event.crossing).Sublist (rows.map Prod.snd) := by
  induction rows generalizing x with
  | nil => exact .slnil
  | cons row rest ih =>
    simp only [strandVisits,List.map_append,List.map_cons]
    unfold visitAt
    split
    · exact .cons_cons _ (ih _)
    · split
      · exact .cons_cons _ (ih _)
      · exact .cons _ (ih _)

theorem strandVisits_label_mem {rows : List (Crossing n × Nat)} {x : Nat} {e : Event}
    (mem : e ∈ strandVisits rows x) : e.crossing ∈ rows.map Prod.snd :=
  (strandVisits_labels rows x).subset (List.mem_map_of_mem mem)

theorem marked_label_outside (front back : List (Crossing n × Nat)) (marked : Crossing n × Nat)
    (unique : ((front ++ marked::back).map Prod.snd).Nodup) :
    marked.2 ∉ front.map Prod.snd ∧ marked.2 ∉ back.map Prod.snd := by
  rw [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at unique
  exact ⟨fun inside => unique.2.2 _ inside _ List.mem_cons_self rfl,unique.2.1.1⟩

theorem visit_at_marked (front back : List (Crossing n × Nat)) (marked : Crossing n × Nat)
    (x : Nat) (e : Event) (label : e.crossing = marked.2)
    (before : marked.2 ∉ front.map Prod.snd) (after : marked.2 ∉ back.map Prod.snd)
    (member : e ∈ strandVisits (front ++ marked::back) x) :
    visitAt marked (followRows front x) = [e] := by
  rw [strandVisits_append,strandVisits,List.mem_append,List.mem_append] at member
  rcases member with inFront | here | inBack
  · exact False.elim (before (label ▸ strandVisits_label_mem inFront))
  · exact visitAt_eq_singleton _ _ here
  · exact False.elim (after (label ▸ strandVisits_label_mem inBack))

theorem swap_touches {row : Crossing n} {x : Nat} :
    touchesColumn row (swap row.index.val x) ↔ touchesColumn row x := by
  unfold touchesColumn swap
  split <;> rename_i left
  · simp [left]
  · split <;> rename_i right
    · simp [right]
    · simp [left,right]

theorem touches_of_visit {row : Crossing n × Nat} {x : Nat} {e : Event}
    (visit : visitAt row x = [e]) : touchesColumn row.1 x := by
  apply Classical.byContradiction
  intro absent
  have empty := (visitAt_eq_nil_iff row x).mpr absent
  rw [visit] at empty
  contradiction

theorem first_visit_prefix_empty (front back : List (Crossing n × Nat)) (x : Nat) (e : Event)
    (outside : e.crossing ∉ front.map Prod.snd)
    (first : (strandVisits (front ++ back) x).head? = some e) : strandVisits front x = [] := by
  rw [strandVisits_append,List.head?_append] at first
  cases h : (strandVisits front x).head? with
  | none => exact List.head?_eq_none_iff.mp h
  | some fromFront =>
    have same : fromFront = e := by simpa [h] using first
    exact False.elim (outside (same ▸ strandVisits_label_mem (List.mem_of_head? h)))

theorem last_visit_suffix_empty (front back : List (Crossing n × Nat)) (x : Nat) (e : Event)
    (outside : e.crossing ∉ back.map Prod.snd)
    (last : (strandVisits (front ++ back) x).getLast? = some e) :
    strandVisits back (followRows front x) = [] := by
  rw [strandVisits_append,List.getLast?_append] at last
  cases h : (strandVisits back (followRows front x)).getLast? with
  | none => exact List.getLast?_eq_none_iff.mp h
  | some fromBack =>
    have same : fromBack = e := by simpa [h] using last
    exact False.elim (outside (same ▸ strandVisits_label_mem (List.mem_of_getLast? h)))

theorem first_visit_at (front back : List (Crossing n × Nat)) (marked : Crossing n × Nat)
    (x : Nat) (e : Event) (label : e.crossing = marked.2)
    (before : marked.2 ∉ front.map Prod.snd) (after : marked.2 ∉ back.map Prod.snd)
    (first : (strandVisits (front ++ marked::back) x).head? = some e) :
    visitAt marked x = [e] ∧ ∀ row ∈ front, ¬ touchesColumn row.1 x := by
  have empty := first_visit_prefix_empty front (marked::back) x e (label ▸ before) first
  have here := visit_at_marked front back marked x e label before after (List.mem_of_head? first)
  rw [followRows_of_no_visits front x empty] at here
  exact ⟨here,untouched_of_no_visits front x empty⟩

theorem first_visit_touches_column (front back : List (Crossing n × Nat)) (marked : Crossing n × Nat)
    (x : Nat) (e : Event) (label : e.crossing = marked.2)
    (before : marked.2 ∉ front.map Prod.snd) (after : marked.2 ∉ back.map Prod.snd)
    (first : (strandVisits (front ++ marked::back) x).head? = some e) :
    touchesColumn marked.1 x ∧ ∀ row ∈ front, ¬ touchesColumn row.1 x := by
  have ⟨here,untouched⟩ := first_visit_at front back marked x e label before after first
  exact ⟨touches_of_visit here,untouched⟩

theorem last_visit_at (front back : List (Crossing n × Nat)) (marked : Crossing n × Nat)
    (x : Nat) (e : Event) (label : e.crossing = marked.2)
    (before : marked.2 ∉ front.map Prod.snd) (after : marked.2 ∉ back.map Prod.snd)
    (last : (strandVisits (front ++ marked::back) x).getLast? = some e) :
    visitAt marked (swap marked.1.index.val (followRows (front ++ marked::back) x)) = [e] := by
  have here := visit_at_marked front back marked x e label before after (List.mem_of_getLast? last)
  have cut : front ++ marked::back = (front ++ [marked]) ++ back := by simp
  rw [cut] at last ⊢
  have empty := last_visit_suffix_empty (front ++ [marked]) back x e (label ▸ after) last
  rw [followRows_append,followRows_of_no_visits back _ empty,followRows_append]
  change visitAt marked (swap marked.1.index.val (swap marked.1.index.val (followRows front x))) = [e]
  rwa [swap_involutive]

theorem after_last_visit_untouched (front back : List (Crossing n × Nat))
    (x : Nat) (e : Event) (outside : e.crossing ∉ back.map Prod.snd)
    (last : (strandVisits (front ++ back) x).getLast? = some e) :
    ∀ row ∈ back, ¬ touchesColumn row.1 (followRows (front ++ back) x) := by
  have empty := last_visit_suffix_empty front back x e outside last
  rw [followRows_append,followRows_of_no_visits back _ empty]
  exact untouched_of_no_visits back _ empty

private theorem linear_orbitPairs {f : Nat → Nat} {start k x y : Nat}
    (member : (x,y) ∈ linearPairs (orbitPrefix f start k)) : y = f x := by
  induction k generalizing start with
  | zero => simp [orbitPrefix,linearPairs] at member
  | succ k ih =>
    rw [orbitPrefix,linearPairs_cons] at member
    rcases List.mem_append.mp member with first | tail
    · cases k with
      | zero => simp [orbitPrefix] at first
      | succ k =>
        have eq : (x,y) = (start,f start) := by simpa [orbitPrefix] using first
        rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]
    · exact ih tail

theorem orbitPairs {f : Nat → Nat} {start k x y : Nat}
    (returned : iterateFrom f start k = start)
    (member : (x,y) ∈ cyclicPairs (orbitPrefix f start k)) : y = f x := by
  rcases cyclicPairs_cases member with pair | ⟨last,head⟩
  · exact linear_orbitPairs pair
  · cases k with
    | zero => simp [orbitPrefix] at head
    | succ k =>
      have tailVisit (s k : Nat) : (orbitPrefix f s (k+1)).getLast? = some (iterateFrom f s k) := by
        induction k generalizing s with
        | zero => rfl
        | succ k ih => exact ih (f s)
      have endEq : iterateFrom f start k = x := (Option.some.inj ((tailVisit start k).symm.trans last))
      have startEq : start = y := by simpa [orbitPrefix] using head
      rw [← endEq,← startEq,← iterateFrom_step f start k]
      exact returned.symm

theorem one_cycle_no_empty_route (rows : List (Crossing n × Nat)) (wide : 0 < n)
    (one : cycleCount (rows.map fun row => row.1.index) = 1) {x : Nat} (inside : x < n+1) :
    strandVisits rows x ≠ [] := by
  intro empty
  let indices := rows.map fun row => row.1.index
  have fixed : follow indices x = x := followRows_of_no_visits rows x empty
  have invariant (y : Nat) : follow indices y = x ↔ y = x := by
    constructor
    · intro same
      have eq : follow indices y = follow indices x := same.trans fixed.symm
      simpa only [follow_reverse] using congrArg (follow indices.reverse) eq
    · intro same
      subst y
      exact fixed
  let y := if x = 0 then 1 else 0
  have fit : y < n+1 := by dsimp [y]; split <;> omega
  have distinct : y ≠ x := by dsimp [y]; split <;> omega
  have same := (cycleCount_one_iff indices).mp one ⟨x,inside⟩ ⟨y,fit⟩
  exact distinct ((same.invariant (p := fun v => v = x) invariant).mp rfl)

/-- A consecutive pair follows a single strand or the end of one strand
and the beginning of its closure successor. -/
theorem braidCode_adjacent_cases {b : Braid} {labels : List Nat} {code : Code} {a c : Event}
    (read : braidCode b labels = some code) (wide : 0 < b.gaps) (pair : (a,c) ∈ cyclicPairs code) :
    let rows := b.word.zip labels
    (∃ x, (a,c) ∈ linearPairs (strandVisits rows x)) ∨
    ∃ x, (strandVisits rows x).getLast? = some a ∧
      (strandVisits rows (followRows rows x)).head? = some c := by
  dsimp only
  let rows := b.word.zip labels
  let indices := b.word.map Crossing.index
  let circuit := orbitPrefix (follow indices) 0 (b.gaps+1)
  have ⟨size,_,knot⟩ := (braidCode_isSome_iff b labels).mp (by simp [read])
  have correctIndices : (rows.map fun row => row.1.index) = indices := by
    change rows.map (Crossing.index ∘ Prod.fst) = _
    rw [← List.map_map,List.map_fst_zip (Nat.le_of_eq size)]
  have one : cycleCount indices = 1 := by
    rw [← componentCount_eq_cycleCount b.word]
    exact knot
  have full := (fullOrbit_iff_cycleCount_one indices).mpr one
  have covers := orbitPrefix_perm_range indices full.1
  have visits_nonempty (x : Nat) (included : x ∈ circuit) : strandVisits rows x ≠ [] := by
    apply one_cycle_no_empty_route rows wide (by rwa [correctIndices])
    exact List.mem_range.mp (covers.mem_iff.mp included)
  have split := braidCode_eq_strandVisits read
  change code = circuit.flatMap (strandVisits rows) at split
  rw [split] at pair
  rcases cyclicPairs_flatMap visits_nonempty pair with ⟨x,_,inside⟩ | ⟨x,y,next,last,first⟩
  · exact Or.inl ⟨x,inside⟩
  · have nextCol : y = followRows rows x := by
      unfold followRows
      rw [correctIndices]
      exact orbitPairs full.2 next
    exact Or.inr ⟨x,last,nextCol ▸ first⟩

end Jones.GaussReidemeister
