import Proofs.CornerLoopCancellation

/-!
# Loop compatibility at a raw Jones endpoint

A maximal switch sequence only splits circles. Its resulting partition
is the common refinement of the partitions from its individual
switches. This gives a pairwise criterion for extremal states.
-/

namespace Jones.Khovanov.ResolutionLabelDegree.Bridge

open ComponentGraph

private theorem joined_path_or_affected (b : Bridge) {x y : Vertex} (h : Connected b.joined x y) :
    Connected b.edges x y ∨ (b.Affected x ∧ b.Affected y) := by
  induction h with
  | refl => exact .inl (.refl _)
  | edge hm =>
    rcases List.mem_append.mp hm with hm | hm
    · exact .inl (.edge hm)
    · cases List.mem_singleton.mp hm
      exact .inr ⟨.inl (.refl _),.inr (.refl _)⟩
  | symm _ ih =>
    exact ih.elim (fun h => .inl h.symm) (fun h => .inr ⟨h.2,h.1⟩)
  | trans left right hl hr =>
    rcases hl with old | affected
    · rcases hr with old' | affected'
      · exact .inl (old.trans old')
      · exact .inr ⟨(b.affected_join left).mpr affected'.1,affected'.2⟩
    · exact .inr ⟨affected.1,(b.affected_join right).mp affected.2⟩

/-- A new path from adjoining a single bridge has endpoints in its
two distinct incident components. -/
theorem joined_path_cases (b : Bridge) {x y : Vertex} (h : Connected b.joined x y) :
    Connected b.edges x y ∨
      (Connected b.edges x b.a ∧ Connected b.edges b.b y) ∨
      (Connected b.edges x b.b ∧ Connected b.edges b.a y) := by
  rcases joined_path_or_affected b h with old | ⟨left,right⟩
  · exact .inl old
  · rcases left with left | left <;> rcases right with right | right
    · exact .inl (left.symm.trans right)
    · exact .inr (.inl ⟨left.symm,right⟩)
    · exact .inr (.inr ⟨left.symm,right⟩)
    · exact .inl (left.symm.trans right)

end Jones.Khovanov.ResolutionLabelDegree.Bridge

namespace Jones.Khovanov.Adequacy

open scoped Classical

open ComponentGraph ConcreteCube ResolutionComponents SmoothingOrientation
open BraidSaddleConnectivity (switchBridge)

def saddleTails (word : BraidWord n) (i : Fin word.length) : Edge :=
  (source i.val word[i.val].index.val,source i.val (word[i.val].index.val+1))

private theorem tails_connected_iff_diagonal (word : BraidWord n) (bits : Fin word.length → Bool)
    (i : Fin word.length) :
    Connected (closedEdges (rows word bits)) (saddleTails word i).1 (saddleTails word i).2 ↔
      Connected (closedEdges (rows word bits)) (i.val,word[i.val].index.val)
        (i.val+1,word[i.val].index.val+1) :=
  BraidSaddleConnectivity.source_connected_iff_diagonal _ (rowAt_spec word bits i)

theorem toggle_splits_iff (word : BraidWord n) (bits : Fin word.length → Bool) (i : Fin word.length) :
    componentCount (rows word bits) + 1 = componentCount (rows word (toggle bits i)) ↔
      Connected (closedEdges (rows word bits)) (saddleTails word i).1 (saddleTails word i).2 := by
  rw [tails_connected_iff_diagonal]
  have merges := toggle_merges_iff word bits i
  constructor
  · intro split
    apply Classical.byContradiction
    intro separate
    have merge := merges.mpr separate
    omega
  · intro together
    rcases toggle_count_cases word bits i with merge | split
    · exact ((merges.mp merge) together).elim
    · exact split

private theorem split_partitions (word : BraidWord n) (bits : Fin word.length → Bool) (i : Fin word.length)
    (split : componentCount (rows word bits) + 1 = componentCount (rows word (toggle bits i))) :
    let a := (saddleTails word i).1
    let b := (saddleTails word i).2
    let old := closedEdges (rows word bits)
    let new := closedEdges (rows word (toggle bits i))
    (¬ Connected new a b) ∧
      (∀ x y, Connected new x y → Connected old x y) ∧
      (∀ x y, Connected old x y → Connected new x y ∨
        (Connected new x a ∧ Connected new b y) ∨ (Connected new x b ∧ Connected new a y)) := by
  let rs := orientedRows word bits
  let a := (saddleTails word i).1
  let b := (saddleTails word i).2
  let spec := rowAt_spec word bits i
  let bridge := switchBridge rs spec
  have relate := BraidSaddleConnectivity.switch_connectivity rs spec
  dsimp only at relate
  change (((∀ x y, Connected (closedEdges (rows word bits)) x y ↔ Connected bridge.edges x y) ∧
      (∀ x y, Connected (closedEdges ((rs.set i.val (word[i.val].index, !(atCrossing word bits i).2)).map toRouting)) x y ↔
        Connected bridge.joined x y)) ∨
    ((∀ x y, Connected (closedEdges (rows word bits)) x y ↔ Connected bridge.joined x y) ∧
      (∀ x y, Connected (closedEdges ((rs.set i.val (word[i.val].index, !(atCrossing word bits i).2)).map toRouting)) x y ↔
        Connected bridge.edges x y))) at relate
  rw [← rows_toggle word bits i] at relate
  rcases relate with ⟨old,_⟩ | ⟨old,new⟩
  · have together := (toggle_splits_iff word bits i).mp split
    exact (bridge.separate ((old a b).mp together)).elim
  · refine ⟨fun h => bridge.separate ((new a b).mp h), ?_, ?_⟩
    · exact fun x y h => (old x y).mpr (bridge.lift ((new x y).mp h))
    · intro x y h
      rcases bridge.joined_path_cases ((old x y).mp h) with connected | ⟨left,right⟩ | ⟨left,right⟩
      · exact .inl ((new x y).mpr connected)
      · exact .inr (.inl ⟨(new x a).mpr left,(new b y).mpr right⟩)
      · exact .inr (.inr ⟨(new x b).mpr left,(new a y).mpr right⟩)

/-- The selected toggles attain the maximum possible increase in circle
count from an arbitrary smoothing. -/
def MaximalSwitchesFrom (b : Braid) (base : Fin b.word.length → Bool) (chosen : List (Fin b.word.length)) : Prop :=
  componentCount (rows b.word (switchedCodeFrom base chosen)) =
    componentCount (rows b.word base) + chosen.length

private theorem maximal_nil (b : Braid) (base : Fin b.word.length → Bool) : MaximalSwitchesFrom b base [] := by
  simp [MaximalSwitchesFrom]

private theorem maximal_perm {b : Braid} {base : Fin b.word.length → Bool} {chosen other : List (Fin b.word.length)}
    (p : chosen.Perm other) (h : MaximalSwitchesFrom b base chosen) : MaximalSwitchesFrom b base other := by
  unfold MaximalSwitchesFrom at h ⊢
  rwa [← switchedFrom_of_perm base p, ← p.length_eq]

private theorem switched_count_le (b : Braid) (base : Fin b.word.length → Bool) (chosen : List (Fin b.word.length)) :
    componentCount (rows b.word (switchedCodeFrom base chosen)) ≤
      componentCount (rows b.word base) + chosen.length := by
  simpa only [List.append_nil,switchedFrom_nil] using extra_switches_bound_from b.word base [] chosen

/-- A subset of a maximal switching sequence is itself maximal. -/
private theorem maximal_sublist_from {b : Braid} {base : Fin b.word.length → Bool} {chosen full : List (Fin b.word.length)}
    (sub : chosen.Sublist full) (maximal : MaximalSwitchesFrom b base full) : MaximalSwitchesFrom b base chosen := by
  obtain ⟨extra,order⟩ := sub.exists_perm_append
  have perm := order.trans (List.perm_append_comm (l₁ := chosen) (l₂ := extra))
  have top := maximal_perm perm maximal
  have bound := extra_switches_bound_from b.word base chosen extra
  have old := switched_count_le b base chosen
  unfold MaximalSwitchesFrom at top ⊢
  rw [List.length_append] at top
  omega

private theorem maximal_split {b : Braid} {base : Fin b.word.length → Bool} {chosen : List (Fin b.word.length)}
    {i : Fin b.word.length} (fresh : i ∉ chosen) (maximal : MaximalSwitchesFrom b base (i :: chosen)) :
    componentCount (rows b.word (switchedCodeFrom base chosen)) + 1 =
      componentCount (rows b.word (toggle (switchedCodeFrom base chosen) i)) := by
  have before := maximal_sublist_from (List.sublist_cons_self i chosen) maximal
  unfold MaximalSwitchesFrom at maximal before
  rw [switchedFrom_cons base _ i fresh,List.length_cons] at maximal
  omega

private theorem connected_split_cons {b : Braid} {base : Fin b.word.length → Bool} {chosen : List (Fin b.word.length)}
    {i : Fin b.word.length} (fresh : i ∉ chosen) (maximal : MaximalSwitchesFrom b base (i :: chosen)) :
    let a := (saddleTails b.word i).1
    let z := (saddleTails b.word i).2
    let old := closedEdges (rows b.word (switchedCodeFrom base chosen))
    let new := closedEdges (rows b.word (switchedCodeFrom base (i :: chosen)))
    (¬ Connected new a z) ∧
      (∀ x y, Connected new x y → Connected old x y) ∧
      (∀ x y, Connected old x y → Connected new x y ∨
        (Connected new x a ∧ Connected new z y) ∨ (Connected new x z ∧ Connected new a y)) := by
  rw [switchedFrom_cons base _ i fresh]
  exact split_partitions b.word _ i (maximal_split fresh maximal)

private theorem maximal_append_refines (b : Braid) (base : Fin b.word.length → Bool) (extra chosen : List (Fin b.word.length))
    (nd : (extra ++ chosen).Nodup) (maximal : MaximalSwitchesFrom b base (extra ++ chosen))
    {x y : Vertex} (path : Connected (closedEdges (rows b.word (switchedCodeFrom base (extra ++ chosen)))) x y) :
    Connected (closedEdges (rows b.word (switchedCodeFrom base chosen))) x y := by
  induction extra with
  | nil => exact path
  | cons i extra ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    exact ih tail (maximal_sublist_from (List.sublist_cons_self i (extra ++ chosen)) maximal)
      ((connected_split_cons fresh maximal).2.1 x y path)

/-- A maximal selection refines the partition of every subselection. -/
private theorem maximal_refines_from {b : Braid} {base : Fin b.word.length → Bool} {chosen full : List (Fin b.word.length)}
    (nd : full.Nodup) (maximal : MaximalSwitchesFrom b base full) (sub : chosen.Sublist full)
    {x y : Vertex} (path : Connected (closedEdges (rows b.word (switchedCodeFrom base full))) x y) :
    Connected (closedEdges (rows b.word (switchedCodeFrom base chosen))) x y := by
  obtain ⟨extra,order⟩ := sub.exists_perm_append
  have perm := order.trans (List.perm_append_comm (l₁ := chosen) (l₂ := extra))
  rw [switchedFrom_of_perm base perm] at path
  exact maximal_append_refines b base extra chosen (perm.nodup_iff.mp nd) (maximal_perm perm maximal) path

/-- The circle partition after a maximal selection is exactly the
common refinement of the original partition and each singleton split. -/
private theorem maximal_connected_iff_from {b : Braid} {base : Fin b.word.length → Bool} {chosen : List (Fin b.word.length)}
    (nd : chosen.Nodup) (maximal : MaximalSwitchesFrom b base chosen) (x y : Vertex) :
    Connected (closedEdges (rows b.word (switchedCodeFrom base chosen))) x y ↔
      Connected (closedEdges (rows b.word base)) x y ∧
        ∀ i ∈ chosen, Connected (closedEdges (rows b.word (switchedCodeFrom base [i]))) x y := by
  constructor
  · intro path
    refine ⟨?_,fun i hi => maximal_refines_from nd maximal (List.singleton_sublist.mpr hi) path⟩
    have old := maximal_refines_from nd maximal (List.nil_sublist chosen) path
    simpa only [switchedFrom_nil] using old
  · intro both
    induction chosen with
    | nil => simpa only [switchedFrom_nil] using both.1
    | cons i rest ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      have tailMax := maximal_sublist_from (List.sublist_cons_self i rest) maximal
      have previous := ih tail tailMax ⟨both.1,fun j hj => both.2 j (List.mem_cons_of_mem _ hj)⟩
      have atHead : [i].Sublist (i :: rest) := List.singleton_sublist.mpr List.mem_cons_self
      have oneMax := maximal_sublist_from atHead maximal
      have oneSplit := connected_split_cons (chosen := []) (by simp) oneMax
      have onePath := both.2 i List.mem_cons_self
      rcases (connected_split_cons fresh maximal).2.2 x y previous with fine | ⟨left,right⟩ | ⟨left,right⟩
      · exact fine
      · have al := maximal_refines_from nd maximal atHead left
        have ar := maximal_refines_from nd maximal atHead right
        exact (oneSplit.1 (al.symm.trans (onePath.trans ar.symm))).elim
      · have al := maximal_refines_from nd maximal atHead left
        have ar := maximal_refines_from nd maximal atHead right
        exact (oneSplit.1 (ar.trans (onePath.symm.trans al))).elim

private theorem maximal_cons_of_connected {b : Braid} {base : Fin b.word.length → Bool} {chosen : List (Fin b.word.length)}
    (maximal : MaximalSwitchesFrom b base chosen) {i : Fin b.word.length} (fresh : i ∉ chosen)
    (connected : Connected (closedEdges (rows b.word (switchedCodeFrom base chosen)))
      (saddleTails b.word i).1 (saddleTails b.word i).2) : MaximalSwitchesFrom b base (i :: chosen) := by
  have split := (toggle_splits_iff b.word (switchedCodeFrom base chosen) i).mpr connected
  unfold MaximalSwitchesFrom at maximal ⊢
  rw [switchedFrom_cons base _ i fresh,List.length_cons]
  omega

/-- The two saddle tails belong to one circle in the given smoothing. -/
def LoopAt (b : Braid) (base : Fin b.word.length → Bool) (i : Fin b.word.length) : Prop :=
  Connected (closedEdges (rows b.word base)) (saddleTails b.word i).1 (saddleTails b.word i).2

/-- Every chosen switch splits on its own, and switching any one of them
leaves each other chosen switch a split. -/
def IndependentSwitchesFrom (b : Braid) (base : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) : Prop :=
  (∀ i ∈ chosen, LoopAt b base i) ∧
    ∀ i ∈ chosen, ∀ j ∈ chosen, i ≠ j → LoopAt b (switchedCodeFrom base [i]) j

private theorem maximal_singleton_iff_loop_at (b : Braid) (base : Fin b.word.length → Bool) (i : Fin b.word.length) :
    MaximalSwitchesFrom b base [i] ↔ LoopAt b base i := by
  constructor
  · intro maximal
    have count := maximal_split (chosen := []) (by simp) maximal
    rw [switchedFrom_nil] at count
    exact (toggle_splits_iff b.word _ i).mp count
  · intro connected
    apply maximal_cons_of_connected (maximal_nil b base) (by simp)
    simpa only [switchedFrom_nil, LoopAt] using connected

private theorem compatible_of_maximal_from {b : Braid} {base : Fin b.word.length → Bool} {chosen : List (Fin b.word.length)}
    (nd : chosen.Nodup) (maximal : MaximalSwitchesFrom b base chosen) {i j : Fin b.word.length}
    (hi : i ∈ chosen) (hj : j ∈ chosen) (distinct : i ≠ j) : LoopAt b (switchedCodeFrom base [i]) j := by
  let rest := chosen.erase j
  have ord : chosen.Perm (j :: rest) := List.perm_cons_erase hj
  have full := maximal_perm ord maximal
  obtain ⟨fresh,tail⟩ := List.nodup_cons.mp (ord.nodup_iff.mp nd)
  have tailMax := maximal_sublist_from (List.sublist_cons_self j rest) full
  have split := maximal_split fresh full
  have together := (toggle_splits_iff b.word (switchedCodeFrom base rest) j).mp split
  have remains : i ∈ rest := List.mem_erase_of_ne distinct |>.mpr hi
  exact maximal_refines_from tail tailMax (List.singleton_sublist.mpr remains) together

/-- Pairwise compatibility of loop crossings is sufficient and necessary
for the maximal circle count from any initial smoothing. -/
theorem maximal_switches_from_iff_independent {b : Braid} {base : Fin b.word.length → Bool} {chosen : List (Fin b.word.length)}
    (nd : chosen.Nodup) : MaximalSwitchesFrom b base chosen ↔ IndependentSwitchesFrom b base chosen := by
  constructor
  · intro maximal
    refine ⟨?_,?_⟩
    · intro i hi
      exact (maximal_singleton_iff_loop_at b base i).mp (maximal_sublist_from (List.singleton_sublist.mpr hi) maximal)
    · exact fun _ hi _ hj different => compatible_of_maximal_from nd maximal hi hj different
  · intro independent
    induction chosen with
    | nil => exact maximal_nil b base
    | cons i rest ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      have picked : IndependentSwitchesFrom b base rest :=
        ⟨fun j hj => independent.1 j (List.mem_cons_of_mem _ hj),
          fun j hj k hk => independent.2 j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)⟩
      have previous := ih tail picked
      apply maximal_cons_of_connected previous fresh
      apply (maximal_connected_iff_from tail previous _ _).mpr
      exact ⟨(independent.1 i List.mem_cons_self),
        fun j hj => independent.2 j (List.mem_cons_of_mem _ hj) i List.mem_cons_self
          (fun eq => fresh (eq ▸ hj))⟩

/-- The chosen states attain the maximal possible number of circles
relative to the constant state. -/
def MaximalSwitches (b : Braid) (base : Bool) (chosen : List (Fin b.word.length)) : Prop :=
  componentCount (rows b.word (switchedCode base chosen)) =
    componentCount (cornerRows b.word base) + chosen.length

theorem maximal_sublist {b : Braid} {base : Bool} {chosen full : List (Fin b.word.length)}
    (sub : chosen.Sublist full) (maximal : MaximalSwitches b base full) : MaximalSwitches b base chosen :=
  maximal_sublist_from sub maximal

theorem maximal_refines {b : Braid} {base : Bool} {chosen full : List (Fin b.word.length)}
    (nd : full.Nodup) (maximal : MaximalSwitches b base full) (sub : chosen.Sublist full)
    {x y : Vertex} (path : Connected (closedEdges (rows b.word (switchedCode base full))) x y) :
    Connected (closedEdges (rows b.word (switchedCode base chosen))) x y :=
  maximal_refines_from nd maximal sub path

theorem maximal_connected_iff {b : Braid} {base : Bool} {chosen : List (Fin b.word.length)}
    (nd : chosen.Nodup) (maximal : MaximalSwitches b base chosen) (x y : Vertex) :
    Connected (closedEdges (rows b.word (switchedCode base chosen))) x y ↔
      Connected (closedEdges (cornerRows b.word base)) x y ∧
        ∀ i ∈ chosen, Connected (closedEdges (rows b.word (switchedCode base [i]))) x y :=
  maximal_connected_iff_from nd maximal x y

theorem cornerLoop_iff_tails (b : Braid) (base : Bool) (i : Fin b.word.length) :
    CornerLoop b base i ↔ Connected (closedEdges (cornerRows b.word base))
      (saddleTails b.word i).1 (saddleTails b.word i).2 := by
  exact ((tails_connected_iff_diagonal b.word (fun _ => base) i).trans
    (corner_diagonal_connected_iff b.word base i)).symm

theorem maximal_singleton_iff_loop (b : Braid) (base : Bool) (i : Fin b.word.length) :
    MaximalSwitches b base [i] ↔ CornerLoop b base i :=
  (maximal_singleton_iff_loop_at b (fun _ => base) i).trans (cornerLoop_iff_tails b base i).symm

/-- Two loop selections are compatible when switching the first
leaves the second's two tails on one circle. -/
def LoopsCompatible (b : Braid) (base : Bool) (i j : Fin b.word.length) : Prop :=
  Connected (closedEdges (rows b.word (switchedCode base [i])))
    (saddleTails b.word j).1 (saddleTails b.word j).2

def CornerIndependent (b : Braid) (base : Bool) (chosen : List (Fin b.word.length)) : Prop :=
  (∀ i ∈ chosen, CornerLoop b base i) ∧
    ∀ i ∈ chosen, ∀ j ∈ chosen, i ≠ j → LoopsCompatible b base i j

private theorem compatible_of_maximal {b : Braid} {base : Bool} {chosen : List (Fin b.word.length)}
    (nd : chosen.Nodup) (maximal : MaximalSwitches b base chosen) {i j : Fin b.word.length}
    (hi : i ∈ chosen) (hj : j ∈ chosen) (distinct : i ≠ j) : LoopsCompatible b base i j :=
  compatible_of_maximal_from nd maximal hi hj distinct

/-- At a constant smoothing the maximal selections are exactly the
independent selections of corner loops. -/
theorem maximal_switches_iff_independent {b : Braid} {base : Bool} {chosen : List (Fin b.word.length)}
    (nd : chosen.Nodup) : MaximalSwitches b base chosen ↔ CornerIndependent b base chosen := by
  refine (maximal_switches_from_iff_independent (base := fun _ => base) nd).trans ?_
  exact and_congr (forall_congr' fun i => imp_congr_right fun _ => (cornerLoop_iff_tails b base i).symm) Iff.rfl

/-- Compatibility is symmetric on distinct loops, so the incompatible
pairs define an undirected graph on the loop crossings. -/
theorem loops_compatible_symm {b : Braid} {base : Bool} {i j : Fin b.word.length}
    (hi : CornerLoop b base i) (hj : CornerLoop b base j) (ne : i ≠ j) :
    LoopsCompatible b base i j ↔ LoopsCompatible b base j i := by
  have swap {u v : Fin b.word.length} (loop : CornerLoop b base u) (distinct : u ≠ v)
      (compat : LoopsCompatible b base u v) : LoopsCompatible b base v u := by
    have fresh : v ∉ [u] := by simp [Ne.symm distinct]
    have maximal := maximal_cons_of_connected ((maximal_singleton_iff_loop b base u).mpr loop) fresh compat
    have nd : ([v,u] : List (Fin b.word.length)).Nodup := by simp [Ne.symm distinct]
    exact compatible_of_maximal nd maximal List.mem_cons_self (by simp) (Ne.symm distinct)
  exact ⟨swap hi ne,swap hj ne.symm⟩

/-- The graph on loop crossings whose edges record incompatible
switches. -/
def CornerLoopConflict (b : Braid) (base : Bool) (i j : Fin b.word.length) : Prop :=
  CornerLoop b base i ∧ CornerLoop b base j ∧ i ≠ j ∧ ¬ LoopsCompatible b base i j

theorem cornerLoopConflict_symm (b : Braid) (base : Bool) (i j : Fin b.word.length) :
    CornerLoopConflict b base i j ↔ CornerLoopConflict b base j i := by
  constructor
  · rintro ⟨hi,hj,ne,conflict⟩
    exact ⟨hj,hi,ne.symm,fun h => conflict ((loops_compatible_symm hi hj ne).mpr h)⟩
  · rintro ⟨hj,hi,ne,conflict⟩
    exact ⟨hi,hj,ne.symm,fun h => conflict ((loops_compatible_symm hi hj ne.symm).mp h)⟩

/-- The side tag gives a bipartition of the loop conflict graph. -/
theorem cornerLoopConflict_different_tags {b : Braid} {base : Bool} {i j : Fin b.word.length}
    (conflict : CornerLoopConflict b base i j) : crossingTag b base i ≠ crossingTag b base j := by
  obtain ⟨hi,hj,ne,off⟩ := conflict
  intro same
  have nd : ([i,j] : List (Fin b.word.length)).Nodup := by simp [ne]
  have agrees (k : Fin b.word.length) (hk : k ∈ [i,j]) : crossingTag b base k = crossingTag b base i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl
    · rfl
    · exact same.symm
  have loops (k : Fin b.word.length) (hk : k ∈ [i,j]) : CornerLoop b base k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  have maximal : MaximalSwitches b base [i,j] :=
    corner_same_side_loops_split b base [i,j] nd _ agrees loops
  exact off (compatible_of_maximal nd maximal (by simp) (by simp) ne)

noncomputable def cornerIndependentWeight (b : Braid) (base : Bool) (chosen : List (Fin b.word.length)) : Int :=
  if CornerIndependent b base chosen then paritySign (chosen.length : Int) else 0

/-- The signed sum of independent loop selections at the corner. -/
noncomputable def cornerIndependentSum (b : Braid) (base : Bool) : Int :=
  ((choices b.word.length).attach.map
    (fun c => cornerIndependentWeight b base (selectedCrossings base (codeOfChoice c)))).sum

private theorem corner_endpoint_term_independent (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool) :
    cubeEulerTerm b.word (cornerQuantum b base) bits =
      cornerSign b base * cornerIndependentWeight b base (selectedCrossings base bits) := by
  let chosen := selectedCrossings base bits
  have nd : chosen.Nodup := (List.nodup_finRange _).filter _
  unfold cubeEulerTerm cornerIndependentWeight
  rw [corner_term_sign]
  by_cases independent : CornerIndependent b base chosen
  · have count := (maximal_switches_iff_independent nd).mpr independent
    change componentCount (rows b.word (switchedCode base chosen)) =
      componentCount (cornerRows b.word base) + chosen.length at count
    rw [switchedCode_selectedCrossings] at count
    rw [ite_eq_left independent,corner_label_one b base bits count, Int.mul_one]
  · have bound := raw_count_bound b base bits
    change componentCount (rows b.word bits) ≤ componentCount (cornerRows b.word base) + chosen.length at bound
    have strictly : componentCount (rows b.word bits) + 1 ≤ componentCount (cornerRows b.word base) + chosen.length := by
      have ne : componentCount (rows b.word bits) ≠ componentCount (cornerRows b.word base) + chosen.length := by
        intro count
        apply independent
        apply (maximal_switches_iff_independent nd).mp
        unfold MaximalSwitches
        rwa [switchedCode_selectedCrossings]
      omega
    rw [ite_eq_right independent,corner_label_zero b base bits strictly,Int.mul_zero,Int.mul_zero]

/-- At the raw extremal degree, the signed independent-set sum of the
loop conflict graph gives the Jones coefficient up to the corner sign. -/
theorem corner_endpoint_coeff_eq_independent_sum (b : Braid) (base : Bool) :
    reducedChainEulerCoefficient b (cornerQuantum b base) = cornerSign b base * cornerIndependentSum b base := by
  rw [reducedEuler_sum_codes]
  unfold cornerIndependentSum
  rw [List.map_congr_left (fun c _ => corner_endpoint_term_independent b base (codeOfChoice c)),count_map_mul]

end Jones.Khovanov.Adequacy
