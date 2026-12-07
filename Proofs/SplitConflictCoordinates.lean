import Proofs.TwoSideSwitchCount

/-! Boolean cut coordinates from splitting same-side loops. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube ComponentGraph ResolutionComponents SmoothingOrientation

theorem saddleTails_endpoints (b : Braid) (i : Fin b.word.length) :
    (saddleTails b.word i).1 ∈ closedVertices b.gaps b.word.length ∧
    (saddleTails b.word i).2 ∈ closedVertices b.gaps b.word.length := by
  have row := i.isLt
  have col := b.word[i.val].index.isLt
  constructor <;> simp only [saddleTails, source, mem_closedVertices] <;> split <;> omega

/-- Each loop split singles out the circle containing its first saddle tail. -/
def singletonSplitBit (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length) (x : Vertex) : Bool :=
  let state := rows b.word (toggle bits i)
  circleRepresentative state x == circleRepresentative state (saddleTails b.word i).1

theorem singletonSplitBit_true_iff (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length)
    {x : Vertex} (valid : x ∈ closedVertices b.gaps b.word.length) :
    singletonSplitBit b bits i x = true ↔
      Connected (closedEdges (rows b.word (toggle bits i))) x (saddleTails b.word i).1 := by
  simp only [singletonSplitBit, beq_iff_eq]
  exact (connected_iff_circleRepresentative_eq _ (by simpa [rows] using valid)
    (by simpa [rows] using (saddleTails_endpoints b i).1)).symm

/-- Within one original circle, a split bit agrees exactly on the
vertices that are still connected after the split. -/
theorem singletonSplitBit_eq_iff (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length)
    (loop : LoopAt b bits i) {x y : Vertex} (hx : x ∈ closedVertices b.gaps b.word.length)
    (hy : y ∈ closedVertices b.gaps b.word.length) (oldPath : Connected (closedEdges (rows b.word bits)) x y) :
    singletonSplitBit b bits i x = singletonSplitBit b bits i y ↔
      Connected (closedEdges (rows b.word (toggle bits i))) x y := by
  have split := split_partitions b.word bits i ((toggle_splits_iff b.word bits i).mpr loop)
  have bitX := singletonSplitBit_true_iff b bits i hx
  have bitY := singletonSplitBit_true_iff b bits i hy
  constructor
  · intro same
    rcases split.2.2 x y oldPath with new | ⟨toA, fromZ⟩ | ⟨toZ, fromA⟩
    · exact new
    · have join := bitY.mp (same ▸ bitX.mpr toA)
      exact (split.1 (join.symm.trans fromZ.symm)).elim
    · have join := bitX.mp (same.symm ▸ bitY.mpr fromA.symm)
      exact (split.1 (join.symm.trans toZ)).elim
  · intro path
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => bitY.mpr (path.symm.trans (bitX.mp h)), fun h => bitX.mpr (path.trans (bitY.mp h))⟩

private theorem split_connected_iff_add_tails (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length)
    (loop : LoopAt b bits i) (x y : Vertex) :
    Connected (closedEdges (rows b.word (toggle bits i)) ++ [saddleTails b.word i]) x y ↔
      Connected (closedEdges (rows b.word bits)) x y := by
  have split := split_partitions b.word bits i ((toggle_splits_iff b.word bits i).mpr loop)
  have lift {u v : Vertex} (path : Connected (closedEdges (rows b.word (toggle bits i))) u v) :
      Connected (closedEdges (rows b.word (toggle bits i)) ++ [saddleTails b.word i]) u v :=
    path.map id _ _ (fun _ he => .edge (List.mem_append_left _ he))
  have bridge : Connected (closedEdges (rows b.word (toggle bits i)) ++ [saddleTails b.word i])
      (saddleTails b.word i).1 (saddleTails b.word i).2 :=
    .edge (List.mem_append_right _ (by simp [saddleTails]))
  constructor
  · intro path
    apply path.map id _ _
    intro e mem
    rcases List.mem_append.mp mem with old | added
    · exact split.2.1 _ _ (.edge old)
    · have eq := List.mem_singleton.mp added
      exact eq.symm ▸ loop
  · intro path
    rcases split.2.2 x y path with new | ⟨toA, fromZ⟩ | ⟨toZ, fromA⟩
    · exact lift new
    · exact (lift toA).trans (bridge.trans (lift fromZ))
    · exact (lift toZ).trans (bridge.symm.trans (lift fromA))

private theorem connected_append_iff_of_connected_iff (left right added : List Edge)
    (same : ∀ x y, Connected left x y ↔ Connected right x y) (x y : Vertex) :
    Connected (left ++ added) x y ↔ Connected (right ++ added) x y := by
  have transfer {first second : List Edge} (step : ∀ e ∈ first, Connected second e.1 e.2)
      (path : Connected (first ++ added) x y) : Connected (second ++ added) x y := by
    apply path.map id _ _
    intro e mem
    rcases List.mem_append.mp mem with original | extra
    · exact (step e original).map id _ _ (fun _ edge => .edge (List.mem_append_left _ edge))
    · exact .edge (List.mem_append_right _ extra)
  exact ⟨transfer (fun e mem => (same _ _).mp (.edge mem)),
    transfer (fun e mem => (same _ _).mpr (.edge mem))⟩

/-- Adding the saddle-tail edges of the split crossings restores exactly
the original connectivity. The split crossings are all on one side. -/
theorem connected_after_undo_same_side_loop_splits_iff (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (left : List (Fin b.word.length)) (nd : left.Nodup)
    (tags : ∀ i ∈ left, smoothingTag b bits i = side) (loops : ∀ i ∈ left, LoopAt b bits i) (x y : Vertex) :
    Connected (closedEdges (rows b.word (switchedCodeFrom bits left)) ++ left.map (saddleTails b.word)) x y ↔
      Connected (closedEdges (rows b.word bits)) x y := by
  induction left with
  | nil => simp
  | cons i rest ih =>
    have tailND := (List.nodup_cons.mp nd).2
    have tailTags (j) (hj : j ∈ rest) := tags j (List.mem_cons_of_mem _ hj)
    have tailLoops (j) (hj : j ∈ rest) := loops j (List.mem_cons_of_mem _ hj)
    let tailBits := switchedCodeFrom bits rest
    have fresh := (List.nodup_cons.mp nd).1
    have countTail := same_side_loops_split_from b bits rest tailND side tailTags tailLoops
    have countAll := same_side_loops_split_from b bits (i :: rest) nd side tags loops
    unfold MaximalSwitchesFrom at countTail countAll
    rw [switchedFrom_cons bits rest i fresh, List.length_cons] at countAll
    have split : componentCount (rows b.word tailBits) + 1 = componentCount (rows b.word (toggle tailBits i)) := by
      dsimp only [tailBits]
      omega
    have tailLoop := (toggle_splits_iff b.word tailBits i).mp split
    rw [switchedFrom_cons bits rest i fresh, List.map_cons, ← List.singleton_append, ← List.append_assoc]
    exact (connected_append_iff_of_connected_iff _ _ _
      (split_connected_iff_add_tails b tailBits i tailLoop) x y).trans (ih tailND tailTags tailLoops)

/-- The two tails of a same-side loop disagree only on their own split
coordinate. -/
theorem singletonSplitBit_xor_of_same_side_loops (b : Braid) (bits : Fin b.word.length → Bool)
    (i j : Fin b.word.length) (loopI : LoopAt b bits i) (loopJ : LoopAt b bits j)
    (same : smoothingTag b bits i = smoothingTag b bits j) :
    (singletonSplitBit b bits i (saddleTails b.word j).1 ^^
      singletonSplitBit b bits i (saddleTails b.word j).2) = decide (i = j) := by
  have endpoints := saddleTails_endpoints b j
  have together := singletonSplitBit_eq_iff b bits i loopI endpoints.1 endpoints.2 loopJ
  by_cases eq : i = j
  · subst j
    have split := split_partitions b.word bits i ((toggle_splits_iff b.word bits i).mpr loopI)
    have different := fun h => split.1 (together.mp h)
    rw [decide_eq_true rfl]
    exact bne_iff_ne.mpr different
  · have nd : ([i,j] : List (Fin b.word.length)).Nodup := by simp [eq]
    have member (k) (mem : k ∈ [i,j]) : LoopAt b bits k ∧ smoothingTag b bits k = smoothingTag b bits i := by
      rcases (by simpa using mem : k = i ∨ k = j) with rfl | rfl
      · exact ⟨loopI, rfl⟩
      · exact ⟨loopJ, same.symm⟩
    have maximal := same_side_loops_split_from b bits [i,j] nd (smoothingTag b bits i)
      (fun k hk => (member k hk).2) (fun k hk => (member k hk).1)
    have remains := ((maximal_switches_from_iff_independent nd).mp maximal).2 i (by simp) j (by simp) eq
    have shape : switchedCodeFrom bits [i] = toggle bits i := by funext t; simp [switchedCodeFrom, toggle]
    rw [shape] at remains
    rw [together.mpr remains, Bool.xor_self, decide_eq_false eq]

end Jones.Khovanov.Adequacy
