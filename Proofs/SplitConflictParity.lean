import Proofs.SplitConflictCoordinates

/-! Parity of conflict columns detects even incidence after the first-side splits. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube ComponentGraph ResolutionComponents
open scoped Classical

/-- Sum Boolean values modulo two, with multiplicity. -/
def xorSum (f : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => f x ^^ xorSum f xs

theorem xorSum_congr (xs : List α) {f g : α → Bool} (same : ∀ i ∈ xs, f i = g i) :
    xorSum f xs = xorSum g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [xorSum, same i List.mem_cons_self, ih (fun j hj => same j (List.mem_cons_of_mem _ hj))]

private theorem xor_interchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide +revert

private theorem xor_false_iff_eq (a b : Bool) : (a ^^ b) = false ↔ a = b := by decide +revert

private theorem xorSum_pair (xs : List α) (f g : α → Bool) :
    (xorSum f xs ^^ xorSum g xs) = xorSum (fun x => f x ^^ g x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [xorSum, xor_interchange (f x) (xorSum f xs), ih]

private theorem xorSum_zero (xs : List α) : xorSum (fun _ => false) xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [xorSum, Bool.false_xor, ih]

private theorem xorSum_append (xs ys : List α) (f : α → Bool) :
    xorSum f (xs ++ ys) = (xorSum f xs ^^ xorSum f ys) := by
  induction xs with
  | nil => simp [xorSum]
  | cons x xs ih => simp only [List.cons_append, xorSum, ih, Bool.xor_assoc]

private theorem xorSum_and_left (xs : List α) (c : Bool) (f : α → Bool) :
    xorSum (fun i => c && f i) xs = (c && xorSum f xs) := by
  induction xs with
  | nil => simp [xorSum]
  | cons i xs ih => simp only [xorSum, ih, Bool.and_xor_distrib_left]

private theorem xorSum_swap (xs : List α) (ys : List β) (f : α → β → Bool) :
    xorSum (fun x => xorSum (f x) ys) xs = xorSum (fun y => xorSum (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [xorSum, xorSum_zero]
  | cons x xs ih => simp only [xorSum, ih, xorSum_pair]

private theorem xorSum_diagonal [DecidableEq α] (xs : List α) (nd : xs.Nodup) {i : α} (mem : i ∈ xs)
    (f : α → Bool) : xorSum (fun j => f j && decide (j = i)) xs = f i := by
  induction xs with
  | nil => simp at mem
  | cons j xs ih =>
    obtain ⟨fresh, tailND⟩ := List.nodup_cons.mp nd
    by_cases same : j = i
    · subst j
      have tail : xorSum (fun j => f j && decide (j = i)) xs = false := by
        rw [← xorSum_zero xs]
        apply xorSum_congr
        intro j hj
        have ne : j ≠ i := fun h => fresh (h ▸ hj)
        simp [ne]
      simp [xorSum, tail]
    · have tail : i ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
      simp [xorSum, same, ih tailND tail]

private def splitLinearCombination (b : Braid) (bits : Fin b.word.length → Bool)
    (left : List (Fin b.word.length)) (coeff : Fin b.word.length → Bool) (x : Vertex) : Bool :=
  xorSum (fun i => coeff i && singletonSplitBit b bits i x) left

private theorem splitLinearCombination_difference (b : Braid) (bits : Fin b.word.length → Bool)
    (left : List (Fin b.word.length)) (coeff : Fin b.word.length → Bool) (x y : Vertex) :
    (splitLinearCombination b bits left coeff x ^^ splitLinearCombination b bits left coeff y) =
      xorSum (fun i => coeff i && (singletonSplitBit b bits i x ^^ singletonSplitBit b bits i y)) left := by
  unfold splitLinearCombination
  rw [xorSum_pair]
  exact xorSum_congr left (fun i _ => (Bool.and_xor_distrib_left _ _ _).symm)

private theorem bool_eq_of_connected {edges : List Edge} {f : Vertex → Bool}
    (invariant : ∀ e ∈ edges, f e.1 = f e.2) {x y : Vertex} (path : Connected edges x y) : f x = f y := by
  induction path with
  | refl => rfl
  | @edge a b mem => exact invariant (a, b) mem
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem singletonSplitBit_invariant_of_maximal (b : Braid) (bits : Fin b.word.length → Bool)
    (left : List (Fin b.word.length)) (nd : left.Nodup) (maximal : MaximalSwitchesFrom b bits left)
    {i : Fin b.word.length} (listed : i ∈ left) (loop : LoopAt b bits i) {x y : Vertex}
    (hx : x ∈ closedVertices b.gaps b.word.length) (hy : y ∈ closedVertices b.gaps b.word.length)
    (path : Connected (closedEdges (rows b.word (switchedCodeFrom bits left))) x y) :
    singletonSplitBit b bits i x = singletonSplitBit b bits i y := by
  have both := (maximal_connected_iff_from nd maximal x y).mp path
  have singleton := both.2 i listed
  have shape : switchedCodeFrom bits [i] = toggle bits i := by funext t; simp [switchedCodeFrom, toggle]
  rw [shape] at singleton
  exact (singletonSplitBit_eq_iff b bits i loop hx hy both.1).mpr singleton

/-- On each original circle, every Boolean function constant on the
final split circles is determined up to a constant by its changes along
the reverse diagonals. The single-split bits give the coefficients. -/
theorem split_circle_test_difference (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (left : List (Fin b.word.length)) (nd : left.Nodup)
    (tags : ∀ i ∈ left, smoothingTag b bits i = side) (loops : ∀ i ∈ left, LoopAt b bits i)
    (test : Vertex → Bool)
    (invariant : ∀ x y, Connected (closedEdges (rows b.word (switchedCodeFrom bits left))) x y → test x = test y)
    {x y : Vertex} (old : Connected (closedEdges (rows b.word bits)) x y) :
    (test x ^^ test y) = xorSum (fun i => ((test (saddleTails b.word i).1) ^^ (test (saddleTails b.word i).2)) &&
      (singletonSplitBit b bits i x ^^ singletonSplitBit b bits i y)) left := by
  let coeff (i : Fin b.word.length) := test (saddleTails b.word i).1 ^^ test (saddleTails b.word i).2
  let linear := splitLinearCombination b bits left coeff
  let corrected (z : Vertex) := test z ^^ linear z
  let state := rows b.word (switchedCodeFrom bits left)
  have maximal := same_side_loops_split_from b bits left nd side tags loops
  have edgeInvariant (e : Edge) (mem : e ∈ closedEdges state ++ left.map (saddleTails b.word)) :
      corrected e.1 = corrected e.2 := by
    rcases List.mem_append.mp mem with oldEdge | reverse
    · have ends := closedEdges_endpoints oldEdge
      have h₁ : e.1 ∈ closedVertices b.gaps b.word.length := by simpa [state, rows] using ends.1
      have h₂ : e.2 ∈ closedVertices b.gaps b.word.length := by simpa [state, rows] using ends.2
      have linearEq : linear e.1 = linear e.2 := by
        apply xorSum_congr left
        intro i hi
        rw [singletonSplitBit_invariant_of_maximal b bits left nd maximal hi (loops i hi) h₁ h₂ (.edge oldEdge)]
      change (test e.1 ^^ linear e.1) = (test e.2 ^^ linear e.2)
      rw [invariant _ _ (.edge oldEdge), linearEq]
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp reverse
      let a := (saddleTails b.word j).1
      let z := (saddleTails b.word j).2
      have linearDiff : (linear a ^^ linear z) = coeff j := by
        rw [splitLinearCombination_difference]
        have replace : xorSum (fun i => coeff i && (singletonSplitBit b bits i a ^^ singletonSplitBit b bits i z)) left =
            xorSum (fun i => coeff i && decide (i = j)) left := by
          apply xorSum_congr left
          intro i hi
          rw [singletonSplitBit_xor_of_same_side_loops b bits i j (loops i hi) (loops j hj)
            ((tags i hi).trans (tags j hj).symm)]
        rw [replace]
        exact xorSum_diagonal left nd hj coeff
      apply (xor_false_iff_eq _ _).mp
      change ((test a ^^ linear a) ^^ (test z ^^ linear z)) = false
      rw [xor_interchange, linearDiff, Bool.xor_self]
  have restored := (connected_after_undo_same_side_loop_splits_iff b bits side left nd tags loops x y).mpr old
  have agrees := bool_eq_of_connected edgeInvariant restored
  have diff : ((test x ^^ test y) ^^ (linear x ^^ linear y)) = false := by
    rw [← xor_interchange]
    exact (xor_false_iff_eq _ _).mpr agrees
  exact ((xor_false_iff_eq _ _).mp diff).trans (splitLinearCombination_difference b bits left coeff x y)

/-- Even coordinate sums across a collection of original loop edges
force an even endpoint count on every split circle. -/
theorem split_circle_parity_of_zero_coordinates (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (left : List (Fin b.word.length)) (nd : left.Nodup)
    (tags : ∀ i ∈ left, smoothingTag b bits i = side) (loops : ∀ i ∈ left, LoopAt b bits i)
    (edges : List Edge) (before : ∀ e ∈ edges, Connected (closedEdges (rows b.word bits)) e.1 e.2)
    (zero : ∀ i ∈ left,
      xorSum (fun e => singletonSplitBit b bits i e.1 ^^ singletonSplitBit b bits i e.2) edges = false)
    (test : Vertex → Bool)
    (invariant : ∀ x y, Connected (closedEdges (rows b.word (switchedCodeFrom bits left))) x y → test x = test y) :
    xorSum (fun e => test e.1 ^^ test e.2) edges = false := by
  let coeff (i : Fin b.word.length) := test (saddleTails b.word i).1 ^^ test (saddleTails b.word i).2
  let table (e : Edge) (i : Fin b.word.length) := coeff i && (singletonSplitBit b bits i e.1 ^^ singletonSplitBit b bits i e.2)
  have form : xorSum (fun e => test e.1 ^^ test e.2) edges = xorSum (fun e => xorSum (table e) left) edges :=
    xorSum_congr edges fun e he => split_circle_test_difference b bits side left nd tags loops test invariant (before e he)
  rw [form, xorSum_swap edges left table, ← xorSum_zero left]
  apply xorSum_congr left
  intro i hi
  simp only [table, xorSum_and_left, zero i hi, Bool.and_false]

private theorem xor_cancel_middle (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide +revert

/-- On an original circle, two vertices are connected after adding the
other side's diagonals exactly when their split-bit difference is an
XOR sum of columns of the added diagonals. Repetitions in a witness
list cancel in pairs. -/
theorem connected_added_edges_iff_split_column_sum (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (left : List (Fin b.word.length)) (nd : left.Nodup)
    (tags : ∀ i ∈ left, smoothingTag b bits i = side) (loops : ∀ i ∈ left, LoopAt b bits i)
    (added : List Edge) (original : ∀ e ∈ added, Connected (closedEdges (rows b.word bits)) e.1 e.2)
    {x y : Vertex} (before : Connected (closedEdges (rows b.word bits)) x y) :
    Connected (closedEdges (rows b.word (switchedCodeFrom bits left)) ++ added) x y ↔
      ∃ used : List Edge, used ⊆ added ∧ ∀ i ∈ left,
        xorSum (fun e => singletonSplitBit b bits i e.1 ^^ singletonSplitBit b bits i e.2) used =
          (singletonSplitBit b bits i x ^^ singletonSplitBit b bits i y) := by
  let state := rows b.word (switchedCodeFrom bits left)
  let graph := closedEdges state ++ added
  let diff (i : Fin b.word.length) (e : Edge) := singletonSplitBit b bits i e.1 ^^ singletonSplitBit b bits i e.2
  change Connected graph x y ↔ ∃ used : List Edge, used ⊆ added ∧ ∀ i ∈ left,
    xorSum (diff i) used = diff i (x, y)
  constructor
  · intro path
    clear before
    have maximal := same_side_loops_split_from b bits left nd side tags loops
    induction path with
    | refl z => exact ⟨[], by simp, fun i _ => by simp [xorSum, diff]⟩
    | @edge a z mem =>
      rcases List.mem_append.mp mem with prior | extra
      · refine ⟨[], by simp, ?_⟩
        intro i hi
        have ends := closedEdges_endpoints prior
        have hx : a ∈ closedVertices b.gaps b.word.length := by simpa [state, rows] using ends.1
        have hy : z ∈ closedVertices b.gaps b.word.length := by simpa [state, rows] using ends.2
        have same := singletonSplitBit_invariant_of_maximal b bits left nd maximal hi (loops i hi) hx hy (.edge prior)
        simp [xorSum, diff, same]
      · exact ⟨[(a,z)], by simpa, fun i _ => by simp [xorSum]⟩
    | @symm a z _ ih =>
      obtain ⟨used, subset, equal⟩ := ih
      exact ⟨used, subset, fun i hi => by rw [equal i hi]; exact Bool.xor_comm _ _⟩
    | @trans a mid z _ _ ih₁ ih₂ =>
      obtain ⟨used₁, sub₁, equal₁⟩ := ih₁
      obtain ⟨used₂, sub₂, equal₂⟩ := ih₂
      refine ⟨used₁ ++ used₂, fun e he => (List.mem_append.mp he).elim (@sub₁ e) (@sub₂ e), ?_⟩
      intro i hi
      rw [xorSum_append, equal₁ i hi, equal₂ i hi]
      exact xor_cancel_middle _ _ _
  · rintro ⟨used, subset, equal⟩
    let test (z : Vertex) : Bool := decide (Connected graph z x)
    have invariant (u v : Vertex) (p : Connected graph u v) : test u = test v := by
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => decide_eq_true (p.symm.trans (of_decide_eq_true h)),
        fun h => decide_eq_true (p.trans (of_decide_eq_true h))⟩
    have prior (e : Edge) (mem : e ∈ (x,y) :: used) : Connected (closedEdges (rows b.word bits)) e.1 e.2 := by
      rcases List.mem_cons.mp mem with rfl | inUsed
      · exact before
      · exact original e (subset inUsed)
    have zero (i) (hi : i ∈ left) : xorSum (diff i) ((x,y) :: used) = false := by
      simp only [xorSum, equal i hi, Bool.xor_self]
    have agreement := split_circle_parity_of_zero_coordinates b bits side left nd tags loops ((x,y) :: used)
      prior zero test (fun _ _ h => invariant _ _ (h.map id _ _ (fun _ mem => .edge (List.mem_append_left _ mem))))
    have tail : xorSum (fun e => test e.1 ^^ test e.2) used = false := by
      rw [← xorSum_zero used]
      apply xorSum_congr used
      intro e he
      rw [invariant _ _ (.edge (List.mem_append_right _ (subset he))), Bool.xor_self]
    rw [xorSum, tail, Bool.xor_false] at agreement
    have atX : test x = true := decide_eq_true (.refl _)
    exact (of_decide_eq_true (((xor_false_iff_eq _ _).mp agreement).symm.trans atX) : Connected graph y x).symm

end Jones.Khovanov.Adequacy
