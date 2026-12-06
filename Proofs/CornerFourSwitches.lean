import Proofs.CornerMergeWitnesses

/-! Read the interactions among two pairs of compatible loop crossings. -/

namespace Jones.Khovanov.Adequacy

open ComponentGraph ConcreteCube ResolutionComponents
open scoped Classical

/-- Connectivity of vertices in a fixed braid smoothing. -/
abbrev SmoothingConnected (b : Braid) (bits : Fin b.word.length → Bool) (x y : Vertex) : Prop :=
  Connected (closedEdges (rows b.word bits)) x y

/-- Two saddles have the same unordered pair of incident circles. -/
def SameCirclePair (b : Braid) (bits : Fin b.word.length → Bool) (u v : Edge) : Prop :=
  (SmoothingConnected b bits u.1 v.1 ∧ SmoothingConnected b bits u.2 v.2) ∨
    (SmoothingConnected b bits u.1 v.2 ∧ SmoothingConnected b bits u.2 v.1)

private theorem split_paths (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length)
    (split : LoopAt b bits i) :
    let a := (saddleTails b.word i).1
    let z := (saddleTails b.word i).2
    (¬ SmoothingConnected b (toggle bits i) a z) ∧
      (∀ x y, SmoothingConnected b (toggle bits i) x y → SmoothingConnected b bits x y) ∧
      (∀ x y, SmoothingConnected b bits x y → SmoothingConnected b (toggle bits i) x y ∨
        (SmoothingConnected b (toggle bits i) x a ∧ SmoothingConnected b (toggle bits i) z y) ∨
        (SmoothingConnected b (toggle bits i) x z ∧ SmoothingConnected b (toggle bits i) a y)) :=
  split_partitions b.word bits i ((toggle_splits_iff b.word bits i).mpr split)

private theorem merge_count_of_not_loop (b : Braid) (bits : Fin b.word.length → Bool)
    (i : Fin b.word.length) (nonloop : ¬ LoopAt b bits i) :
    componentCount (rows b.word (toggle bits i)) + 1 = componentCount (rows b.word bits) := by
  rcases toggle_count_cases b.word bits i with merge | split
  · exact merge
  · exact (nonloop ((toggle_splits_iff b.word bits i).mp split)).elim

/-- A merge joins exactly its two incident circles. -/
theorem merge_connected_iff (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length)
    (nonloop : ¬ LoopAt b bits i) (x y : Vertex) :
    SmoothingConnected b (toggle bits i) x y ↔ SmoothingConnected b bits x y ∨
      (SmoothingConnected b bits x (saddleTails b.word i).1 ∧
        SmoothingConnected b bits (saddleTails b.word i).2 y) ∨
      (SmoothingConnected b bits x (saddleTails b.word i).2 ∧
        SmoothingConnected b bits (saddleTails b.word i).1 y) := by
  have merge := merge_count_of_not_loop b bits i nonloop
  have reverse : LoopAt b (toggle bits i) i := by
    apply (toggle_splits_iff b.word (toggle bits i) i).mp
    rwa [toggle_twice]
  have apart := split_paths b (toggle bits i) i reverse
  simp only [toggle_twice] at apart
  constructor
  · exact apart.2.2 x y
  · rintro (old | ⟨left,right⟩ | ⟨left,right⟩)
    · exact apart.2.1 x y old
    · exact (apart.2.1 _ _ left).trans (reverse.trans (apart.2.1 _ _ right))
    · exact (apart.2.1 _ _ left).trans (reverse.symm.trans (apart.2.1 _ _ right))

private theorem loop_after_merge_iff (b : Braid) (bits : Fin b.word.length → Bool)
    {u v : Fin b.word.length} (nonloop : ¬ LoopAt b bits u) :
    LoopAt b (toggle bits u) v ↔ LoopAt b bits v ∨
      SameCirclePair b bits (saddleTails b.word v) (saddleTails b.word u) := by
  unfold LoopAt SameCirclePair
  refine (merge_connected_iff b bits u nonloop _ _).trans ?_
  exact or_congr Iff.rfl (or_congr (and_congr Iff.rfl ⟨Connected.symm,Connected.symm⟩)
    (and_congr Iff.rfl ⟨Connected.symm,Connected.symm⟩))

private theorem switched_pair {m : Nat} (bits : Fin m → Bool) {i j : Fin m} (ne : i ≠ j) :
    switchedCodeFrom bits [i,j] = toggle (toggle bits i) j := by
  rw [switchedFrom_of_perm _ (List.Perm.swap j i []), switchedFrom_cons _ [i] j (by simp [ne.symm]),
    switchedFrom_cons _ [] i (by simp), switchedFrom_nil]

private theorem switched_single {m : Nat} (bits : Fin m → Bool) (i : Fin m) :
    switchedCodeFrom bits [i] = toggle bits i := by
  rw [switchedFrom_cons _ [] i (by simp), switchedFrom_nil]

/-- Two switches both merge precisely when their saddles each join
separate circles and their incident pairs of circles differ. -/
theorem pair_has_two_merges_iff (b : Braid) (bits : Fin b.word.length → Bool)
    {u v : Fin b.word.length} (ne : u ≠ v) :
    componentCount (rows b.word (switchedCodeFrom bits [u,v])) + 2 = componentCount (rows b.word bits) ↔
      ¬ LoopAt b bits u ∧ ¬ LoopAt b bits v ∧
        ¬ SameCirclePair b bits (saddleTails b.word v) (saddleTails b.word u) := by
  constructor
  · intro count
    have noFirst : ¬ LoopAt b bits u := by
      intro loop
      have split := (toggle_splits_iff b.word bits u).mpr loop
      rw [switched_pair bits ne] at count
      rcases toggle_count_cases b.word (toggle bits u) v with merge | splits <;> omega
    have noSecond : ¬ LoopAt b (toggle bits u) v := by
      intro loop
      have split := (toggle_splits_iff b.word (toggle bits u) v).mpr loop
      have merge := merge_count_of_not_loop b bits u noFirst
      rw [switched_pair bits ne] at count
      omega
    exact ⟨noFirst,fun lo => noSecond ((loop_after_merge_iff b bits noFirst).mpr (.inl lo)),
      fun same => noSecond ((loop_after_merge_iff b bits noFirst).mpr (.inr same))⟩
  · rintro ⟨noFirst,noSecond,different⟩
    have first := merge_count_of_not_loop b bits u noFirst
    have rest := merge_count_of_not_loop b (toggle bits u) v fun h =>
      ((loop_after_merge_iff b bits noFirst).mp h).elim noSecond different
    rw [switched_pair bits ne]
    omega

private theorem split_affected (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length)
    (split : LoopAt b bits i) {x y : Vertex} (before : SmoothingConnected b bits x y)
    (separate : ¬ SmoothingConnected b (toggle bits i) x y) :
    SmoothingConnected b bits x (saddleTails b.word i).1 := by
  have paths := split_paths b bits i split
  rcases paths.2.2 x y before with remains | ⟨left,_⟩ | ⟨left,_⟩
  · exact (separate remains).elim
  · exact paths.2.1 _ _ left
  · exact (paths.2.1 _ _ left).trans split.symm

private theorem split_matches_remaining (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length)
    (split : LoopAt b bits i) {a a' z z' : Vertex}
    (oldA : SmoothingConnected b bits a a') (oldZ : SmoothingConnected b bits z z')
    (matched : SmoothingConnected b (toggle bits i) a' z')
    (status : SmoothingConnected b (toggle bits i) a a' ↔ SmoothingConnected b (toggle bits i) z z') :
    SmoothingConnected b (toggle bits i) a z := by
  have paths := split_paths b bits i split
  have apart := paths.1
  rcases paths.2.2 a a' oldA with fine | ⟨al,ar⟩ | ⟨ar,al⟩
  · exact fine.trans (matched.trans ((status.mp fine).symm))
  · rcases paths.2.2 z z' oldZ with fine | ⟨zl,zr⟩ | ⟨zr,zl⟩
    · exact (status.mpr fine).trans (matched.trans fine.symm)
    · exact al.trans zl.symm
    · exact (apart (zl.trans (matched.symm.trans ar.symm))).elim
  · rcases paths.2.2 z z' oldZ with fine | ⟨zl,zr⟩ | ⟨zr,zl⟩
    · exact (status.mpr fine).trans (matched.trans fine.symm)
    · exact (apart (al.trans (matched.trans zr.symm))).elim
    · exact ar.trans zr.symm

private theorem connectivity_of_independent_pair (b : Braid) (bits : Fin b.word.length → Bool)
    {i j : Fin b.word.length} (ne : i ≠ j) (maximal : MaximalSwitchesFrom b bits [i,j]) (x y : Vertex) :
    SmoothingConnected b (switchedCodeFrom bits [i,j]) x y ↔ SmoothingConnected b bits x y ∧
      SmoothingConnected b (toggle bits i) x y ∧ SmoothingConnected b (toggle bits j) x y := by
  have nd : ([i,j] : List (Fin b.word.length)).Nodup := by simp [ne]
  simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, switched_single] using
    maximal_connected_iff_from nd maximal x y

private theorem aligned_pairs_survive (b : Braid) (bits : Fin b.word.length → Bool) {i j : Fin b.word.length}
    (ne : i ≠ j) (maximal : MaximalSwitchesFrom b bits [i,j]) {a a' z z' : Vertex}
    (oldA : SmoothingConnected b bits a a') (oldZ : SmoothingConnected b bits z z')
    (first : SmoothingConnected b (toggle bits i) a z) (second : SmoothingConnected b (toggle bits i) a' z')
    (apart : ¬ SmoothingConnected b (toggle bits i) a a')
    (status : SmoothingConnected b (toggle bits j) a a' ↔ SmoothingConnected b (toggle bits j) z z') :
    SmoothingConnected b (switchedCodeFrom bits [i,j]) a z ∧
      SmoothingConnected b (switchedCodeFrom bits [i,j]) a' z' := by
  have nd : ([i,j] : List (Fin b.word.length)).Nodup := by simp [ne]
  have ind := (maximal_switches_from_iff_independent nd).mp maximal
  have afterFirst : LoopAt b (toggle bits i) j := by
    simpa only [switched_single] using ind.2 i (by simp) j (by simp) ne
  have splitI := split_paths b bits i (ind.1 i (by simp))
  have splitJ := ind.1 j (by simp)
  have connect := connectivity_of_independent_pair b bits ne maximal
  have either : SmoothingConnected b (switchedCodeFrom bits [i,j]) a z ∨
      SmoothingConnected b (switchedCodeFrom bits [i,j]) a' z' := by
    by_cases left : SmoothingConnected b (switchedCodeFrom bits [i,j]) a z
    · exact .inl left
    · apply Or.inr
      apply Classical.byContradiction
      intro right
      rw [switched_pair bits ne] at left right
      have aSide := split_affected b (toggle bits i) j afterFirst first left
      have bSide := split_affected b (toggle bits i) j afterFirst second right
      exact apart (aSide.trans bSide.symm)
  rcases either with left | right
  · have matched := ((connect a z).mp left).2.2
    have afterJ := split_matches_remaining b bits j splitJ oldA.symm oldZ.symm matched
      ⟨fun h => (status.mp h.symm).symm,fun h => (status.mpr h.symm).symm⟩
    exact ⟨left,(connect a' z').mpr ⟨splitI.2.1 _ _ second,second,afterJ⟩⟩
  · have matched := ((connect a' z').mp right).2.2
    have afterJ := split_matches_remaining b bits j splitJ oldA oldZ matched status
    exact ⟨(connect a z).mpr ⟨splitI.2.1 _ _ first,first,afterJ⟩,right⟩

private theorem same_circles_of_crossing_first (b : Braid) (bits : Fin b.word.length → Bool)
    {i j u v : Fin b.word.length} (ne : i ≠ j) (maximal : MaximalSwitchesFrom b bits [i,j])
    (loopU : LoopAt b bits u) (loopV : LoopAt b bits v)
    (crossU : ¬ LoopAt b (toggle bits i) u) (crossV : ¬ LoopAt b (toggle bits i) v)
    (same : LoopAt b (toggle bits j) u ↔ LoopAt b (toggle bits j) v) :
    SameCirclePair b (switchedCodeFrom bits [i,j]) (saddleTails b.word u) (saddleTails b.word v) := by
  have ind := (maximal_switches_from_iff_independent (by simp [ne])).mp maximal
  have paths := split_paths b bits i (ind.1 i (by simp))
  have matchDirect {a a' z z' : Vertex}
      (along : SmoothingConnected b bits a a') (other : SmoothingConnected b bits z z')
      (first : SmoothingConnected b (toggle bits i) a z) (second : SmoothingConnected b (toggle bits i) a' z')
      (apart : ¬ SmoothingConnected b (toggle bits i) a a')
      (same : SmoothingConnected b (toggle bits j) a a' ↔ SmoothingConnected b (toggle bits j) z z') :=
    aligned_pairs_survive b bits ne maximal along other first second apart same
  have reversed : SmoothingConnected b (toggle bits j) (saddleTails b.word u).1 (saddleTails b.word u).2 ↔
      SmoothingConnected b (toggle bits j) (saddleTails b.word v).2 (saddleTails b.word v).1 :=
    ⟨fun h => (same.mp h).symm,fun h => same.mpr h.symm⟩
  rcases paths.2.2 _ _ loopU with fine | ⟨ul,ur⟩ | ⟨ur,ul⟩
  · exact (crossU fine).elim
  · rcases paths.2.2 _ _ loopV with fine | ⟨vl,vr⟩ | ⟨vr,vl⟩
    · exact (crossV fine).elim
    · exact .inl (matchDirect loopU loopV (ul.trans vl.symm) (ur.symm.trans vr) crossU same)
    · exact .inr (matchDirect loopU loopV.symm (ul.trans vl) (ur.symm.trans vr.symm) crossU reversed)
  · rcases paths.2.2 _ _ loopV with fine | ⟨vl,vr⟩ | ⟨vr,vl⟩
    · exact (crossV fine).elim
    · exact .inr (matchDirect loopU loopV.symm (ur.trans vr) (ul.symm.trans vl.symm) crossU reversed)
    · exact .inl (matchDirect loopU loopV (ur.trans vr.symm) (ul.symm.trans vl) crossU same)

/-- After two compatible splits, two former loops on distinct incident
circles have the same unordered incident pair exactly when their
compatibilities with the two splits agree. -/
theorem same_circle_pair_after_two_splits_iff (b : Braid) (bits : Fin b.word.length → Bool)
    {i j u v : Fin b.word.length} (ne : i ≠ j) (maximal : MaximalSwitchesFrom b bits [i,j])
    (loopU : LoopAt b bits u) (loopV : LoopAt b bits v)
    (apartU : ¬ LoopAt b (switchedCodeFrom bits [i,j]) u) :
    SameCirclePair b (switchedCodeFrom bits [i,j]) (saddleTails b.word u) (saddleTails b.word v) ↔
      (LoopAt b (toggle bits i) u ↔ LoopAt b (toggle bits i) v) ∧
      (LoopAt b (toggle bits j) u ↔ LoopAt b (toggle bits j) v) := by
  constructor
  · intro pairs
    have transfer (state : Fin b.word.length → Bool)
        (lift : ∀ {x y}, SmoothingConnected b (switchedCodeFrom bits [i,j]) x y →
          SmoothingConnected b state x y) : LoopAt b state u ↔ LoopAt b state v := by
      rcases pairs with ⟨left,right⟩ | ⟨left,right⟩
      · exact ⟨fun h => (lift left).symm.trans (h.trans (lift right)),
          fun h => (lift left).trans (h.trans (lift right).symm)⟩
      · exact ⟨fun h => (lift right).symm.trans (h.symm.trans (lift left)),
          fun h => (lift left).trans (h.symm.trans (lift right).symm)⟩
    refine ⟨transfer _ (fun h => ?_), transfer _ (fun h => ?_)⟩
    · exact ((connectivity_of_independent_pair b bits ne maximal _ _).mp h).2.1
    · exact ((connectivity_of_independent_pair b bits ne maximal _ _).mp h).2.2
  · rintro ⟨first,second⟩
    by_cases cross : ¬ LoopAt b (toggle bits i) u
    · exact same_circles_of_crossing_first b bits ne maximal loopU loopV cross (fun h => cross (first.mpr h)) second
    · have stay : LoopAt b (toggle bits i) u := Classical.byContradiction cross
      have crossJ : ¬ LoopAt b (toggle bits j) u := fun h => apartU
        ((connectivity_of_independent_pair b bits ne maximal _ _).mpr ⟨loopU,stay,h⟩)
      have order := switchedFrom_of_perm bits (List.Perm.swap j i [])
      have flipped : MaximalSwitchesFrom b bits [j,i] := by
        unfold MaximalSwitchesFrom at *
        rw [← order]
        exact maximal
      rw [order]
      exact same_circles_of_crossing_first b bits ne.symm flipped loopU loopV crossJ
        (fun h => crossJ (second.mpr h)) first

private theorem independent_pair_loop_iff (b : Braid) (bits : Fin b.word.length → Bool)
    {i j u : Fin b.word.length} (ne : i ≠ j) (maximal : MaximalSwitchesFrom b bits [i,j])
    (loop : LoopAt b bits u) : LoopAt b (switchedCodeFrom bits [i,j]) u ↔
      LoopAt b (toggle bits i) u ∧ LoopAt b (toggle bits j) u :=
  (connectivity_of_independent_pair b bits ne maximal _ _).trans ⟨And.right, fun h => ⟨loop,h⟩⟩

/-- The two-by-two conflict matrix for a pair of earlier splits and a
pair of remaining loop saddles, evaluated by its determinant over F₂. -/
noncomputable def loopConflictMinor (b : Braid) (bits : Fin b.word.length → Bool)
    (i j u v : Fin b.word.length) : Bool :=
  (decide (¬ LoopAt b (toggle bits i) u) && decide (¬ LoopAt b (toggle bits j) v)) ^^
    (decide (¬ LoopAt b (toggle bits i) v) && decide (¬ LoopAt b (toggle bits j) u))

private theorem conflict_minor_nonzero_iff (b : Braid) (bits : Fin b.word.length → Bool)
    (i j u v : Fin b.word.length) : loopConflictMinor b bits i j u v = true ↔
      ¬ (LoopAt b (toggle bits i) u ∧ LoopAt b (toggle bits j) u) ∧
      ¬ (LoopAt b (toggle bits i) v ∧ LoopAt b (toggle bits j) v) ∧
      ¬ ((LoopAt b (toggle bits i) u ↔ LoopAt b (toggle bits i) v) ∧
        (LoopAt b (toggle bits j) u ↔ LoopAt b (toggle bits j) v)) := by
  by_cases iu : LoopAt b (toggle bits i) u <;> by_cases iv : LoopAt b (toggle bits i) v <;>
    by_cases ju : LoopAt b (toggle bits j) u <;> by_cases jv : LoopAt b (toggle bits j) v <;>
    simp [loopConflictMinor, iu, iv, ju, jv]

/-- Of four distinct loop switches, with the first two compatible,
exactly two merge if and only if the two-by-two conflict minor is nonzero. -/
theorem four_switches_two_merges_iff (b : Braid) (bits : Fin b.word.length → Bool)
    {i j u v : Fin b.word.length} (nd : ([i,j,u,v] : List (Fin b.word.length)).Nodup)
    (maximal : MaximalSwitchesFrom b bits [i,j]) (loopU : LoopAt b bits u) (loopV : LoopAt b bits v) :
    componentCount (rows b.word (switchedCodeFrom bits [i,j,u,v])) = componentCount (rows b.word bits) ↔
      loopConflictMinor b bits i j u v = true := by
  have permutation : ([i,j,u,v] : List (Fin b.word.length)).Perm ([u,v] ++ [i,j]) :=
    List.perm_append_comm (l₁ := [i,j]) (l₂ := [u,v])
  have swapped := permutation.nodup_iff.mp nd
  have ij : i ≠ j := by simpa using (List.nodup_append.mp swapped).2.1
  have uv : u ≠ v := by simpa using (List.nodup_append.mp swapped).1
  let after := switchedCodeFrom bits [i,j]
  have afterCount : componentCount (rows b.word after) = componentCount (rows b.word bits) + 2 := maximal
  have cod : switchedCodeFrom bits [i,j,u,v] = switchedCodeFrom after [u,v] :=
    (switchedFrom_of_perm bits permutation).trans (switchedFrom_append bits [u,v] [i,j] swapped)
  have eq : componentCount (rows b.word (switchedCodeFrom bits [i,j,u,v])) = componentCount (rows b.word bits) ↔
      componentCount (rows b.word (switchedCodeFrom after [u,v])) + 2 = componentCount (rows b.word after) := by
    rw [cod,afterCount]
    omega
  rw [eq, pair_has_two_merges_iff b after uv, conflict_minor_nonzero_iff b bits i j u v]
  have headU := independent_pair_loop_iff b bits ij maximal loopU
  have headV := independent_pair_loop_iff b bits ij maximal loopV
  change (¬ LoopAt b (switchedCodeFrom bits [i,j]) u ∧ ¬ LoopAt b (switchedCodeFrom bits [i,j]) v ∧ _) ↔ _
  rw [← headU, ← headV]
  refine and_congr_right (fun _ => and_congr_right (fun apartV => ?_))
  have diagrams := same_circle_pair_after_two_splits_iff b bits ij maximal loopV loopU apartV
  exact not_congr (diagrams.trans (and_congr iff_comm iff_comm))

/-- The determinant of the selected two-by-two submatrix of the
constant smoothing's bipartite loop conflict graph. -/
noncomputable def cornerConflictMinor (b : Braid) (base : Bool) (i j u v : Fin b.word.length) : Bool :=
  (decide (CornerLoopConflict b base i u) && decide (CornerLoopConflict b base j v)) ^^
    (decide (CornerLoopConflict b base i v) && decide (CornerLoopConflict b base j u))

private theorem corner_minor_agrees (b : Braid) (base : Bool) {i j u v : Fin b.word.length}
    (nd : ([i,j,u,v] : List (Fin b.word.length)).Nodup)
    (loops : ∀ a ∈ ([i,j,u,v] : List (Fin b.word.length)), CornerLoop b base a) :
    loopConflictMinor b (fun _ => base) i j u v = cornerConflictMinor b base i j u v := by
  have flag {a c : Fin b.word.length} (ha : a ∈ [i,j]) (hc : c ∈ [u,v]) :
      decide (¬ LoopAt b (toggle (fun _ => base) a) c) = decide (CornerLoopConflict b base a c) := by
    change List.Nodup ([i,j] ++ [u,v]) at nd
    have different := (List.nodup_append.mp nd).2.2 a ha c hc
    have loopA := loops a (List.mem_append_left _ ha)
    have loopC := loops c (List.mem_append_right [i,j] hc)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have connected : LoopAt b (toggle (fun _ => base) a) c ↔ LoopsCompatible b base a c := by
      rw [← switched_single (fun _ => base) a]
      rfl
    exact ⟨fun h => ⟨loopA,loopC,different,fun k => h (connected.mpr k)⟩,
      fun h k => h.2.2.2 (connected.mp k)⟩
  simp only [loopConflictMinor, cornerConflictMinor, flag (a := i) (c := u) (by simp) (by simp),
    flag (a := j) (c := v) (by simp) (by simp), flag (a := i) (c := v) (by simp) (by simp),
    flag (a := j) (c := u) (by simp) (by simp)]

private theorem same_side_pair_maximal (b : Braid) (base : Bool) {i j : Fin b.word.length}
    (ne : i ≠ j) (loopI : CornerLoop b base i) (loopJ : CornerLoop b base j)
    (same : crossingTag b base i = crossingTag b base j) : MaximalSwitchesFrom b (fun _ => base) [i,j] := by
  have nd : ([i,j] : List (Fin b.word.length)).Nodup := by simp [ne]
  apply corner_same_side_loops_split b base [i,j] nd (crossingTag b base i)
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · rfl
    · exact same.symm
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact loopI
    · exact loopJ

/-- In a constant smoothing the two-merge test on four loop switches
is the determinant of their conflict minor, when the first two are on
the same side. -/
theorem corner_four_switches_two_merges_iff (b : Braid) (base : Bool) {i j u v : Fin b.word.length}
    (nd : ([i,j,u,v] : List (Fin b.word.length)).Nodup)
    (loops : ∀ a ∈ ([i,j,u,v] : List (Fin b.word.length)), CornerLoop b base a)
    (same : crossingTag b base i = crossingTag b base j) :
    componentCount (rows b.word (switchedCode base [i,j,u,v])) = componentCount (cornerRows b.word base) ↔
      cornerConflictMinor b base i j u v = true := by
  have first : ([i,j] : List (Fin b.word.length)).Nodup := (List.nodup_append.mp nd).1
  have ne : i ≠ j := by simpa using first
  have maximal := same_side_pair_maximal b base ne (loops i (by simp)) (loops j (by simp)) same
  have loopU : LoopAt b (fun _ => base) u := (cornerLoop_iff_tails b base u).mp (loops u (by simp))
  have loopV : LoopAt b (fun _ => base) v := (cornerLoop_iff_tails b base v).mp (loops v (by simp))
  rw [← corner_minor_agrees b base nd loops]
  exact four_switches_two_merges_iff b (fun _ => base) nd maximal loopU loopV

end Jones.Khovanov.Adequacy
