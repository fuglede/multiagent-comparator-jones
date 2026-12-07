import Proofs.AllLoopDeterminant

/-! Decompose the conflict matrix and its determinant across disjoint
components of a one-circle corner. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube
open scoped Classical

private theorem xorSum_filter_of_zero (f : α → Bool) (keep : α → Bool) (xs : List α)
    (discarded : ∀ x ∈ xs, keep x = false → f x = false) :
    xorSum f (xs.filter keep) = xorSum f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (fun y hy => discarded y (List.mem_cons_of_mem _ hy))
    cases flag : keep x
    · simp [flag, xorSum, discarded x List.mem_cons_self flag, rest]
    · simp [flag, xorSum, rest]

private theorem xorSum_false_on (f : α → Bool) (xs : List α)
    (zero : ∀ x ∈ xs, f x = false) : xorSum f xs = false := by
  rw [xorSum_congr xs zero, xorSum_zero]

private theorem rankFrom_block (b : Braid) (base : Bool)
    (rows activeRows outsideRows fixed seen pending : List (Fin b.word.length))
    (partition : ∀ i, i ∈ rows ↔ i ∈ activeRows ∨ i ∈ outsideRows)
    (zeroFixed : ∀ i ∈ activeRows, ∀ j ∈ fixed, cornerConflictEntry b base i j = false)
    (zeroOutside : ∀ i ∈ outsideRows, ∀ j ∈ seen ++ pending, cornerConflictEntry b base i j = false) :
    cornerConflictRankFrom b base rows (fixed ++ seen) pending =
      cornerConflictRankFrom b base activeRows seen pending := by
  induction pending generalizing seen with
  | nil => rfl
  | cons j rest ih =>
    have span : CornerConflictColumnSpan b base rows (fixed ++ seen) j ↔
        CornerConflictColumnSpan b base activeRows seen j := by
      constructor
      · rintro ⟨used, subset, equal⟩
        let keep := fun x => decide (x ∈ seen)
        refine ⟨used.filter keep, ?_, ?_⟩
        · intro x hx
          exact of_decide_eq_true (List.mem_filter.mp hx).2
        · intro i hi
          rw [xorSum_filter_of_zero]
          · exact equal i ((partition i).mpr (.inl hi))
          · intro x hx hOff
            rcases List.mem_append.mp (subset hx) with fixedX | seenX
            · exact zeroFixed i hi x fixedX
            · simp [keep, seenX] at hOff
      · rintro ⟨used, subset, equal⟩
        refine ⟨used, fun x hx => List.mem_append_right _ (subset hx), fun i hi => ?_⟩
        rcases (partition i).mp hi with inside | outside
        · exact equal i inside
        · rw [xorSum_false_on _ used (fun x hx => zeroOutside i outside x (List.mem_append_left _ (subset hx))),
            zeroOutside i outside j (List.mem_append_right _ List.mem_cons_self)]
    rw [cornerConflictRankFrom, cornerConflictRankFrom, span, List.append_assoc]
    rw [ih (seen ++ [j])]
    simpa [List.append_assoc] using zeroOutside

/-- The rank of a block-diagonal conflict matrix is the sum of its block ranks. -/
theorem cornerConflictRank_block_diagonal (b : Braid) (base : Bool)
    (a₁ a₂ c₁ c₂ : List (Fin b.word.length))
    (zero₁₂ : ∀ i ∈ a₁, ∀ j ∈ c₂, cornerConflictEntry b base i j = false)
    (zero₂₁ : ∀ i ∈ a₂, ∀ j ∈ c₁, cornerConflictEntry b base i j = false) :
    cornerConflictRank b base (a₁ ++ a₂) (c₁ ++ c₂) =
      cornerConflictRank b base a₁ c₁ + cornerConflictRank b base a₂ c₂ := by
  unfold cornerConflictRank
  rw [cornerConflictRankFrom_append, List.nil_append]
  have first := rankFrom_block b base (a₁ ++ a₂) a₁ a₂ [] [] c₁
    (fun _ => List.mem_append) (by simp) (by simpa using zero₂₁)
  have second := rankFrom_block b base (a₁ ++ a₂) a₂ a₁ c₁ [] c₂
    (fun _ => List.mem_append.trans or_comm) zero₂₁ (by simpa using zero₁₂)
  rw [← first, ← second]
  simp

/-- The signed sum over switch sets returning to one circle. -/
noncomputable def conflictDeterminantSum (b : Braid) (base : Bool)
    (left right : List (Fin b.word.length)) : Int :=
  sumOverSubsets (fun a => sumOverSubsets (conflictDeterminantWeight b base a) right) left

theorem conflictDeterminantSum_perm (b : Braid) (base side : Bool)
    {left right otherLeft otherRight : List (Fin b.word.length)}
    (lp : left.Perm otherLeft) (rp : right.Perm otherRight) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side) :
    conflictDeterminantSum b base left right = conflictDeterminantSum b base otherLeft otherRight := by
  unfold conflictDeterminantSum
  have p := List.nodup_append.mp nd
  have permL : sumOverSubsets (fun a => sumOverSubsets (conflictDeterminantWeight b base a) right) left =
      sumOverSubsets (fun a => sumOverSubsets (conflictDeterminantWeight b base a) right) otherLeft := by
    apply subsetSum_perm_of_nodup lp p.1
    intro a₁ a₂ order selected included
    apply subsetSum_congr_sublist right
    intro c rc
    have cut : (a₁ ++ c).Nodup := List.nodup_append.mpr
      ⟨selected, rc.nodup p.2.1, fun i hi j hj => p.2.2 i (included hi) j (rc.subset hj)⟩
    have rank := cornerConflictRank_eq_of_side_perms b base side order (.refl c) cut
      (fun i hi => leftSide i (included hi)) (fun j hj => rightSide j (rc.subset hj))
    simp only [conflictDeterminantWeight, order.length_eq, rank]
  rw [permL]
  apply subsetSum_congr_sublist otherLeft
  intro a la
  apply subsetSum_perm_of_nodup rp p.2.1
  intro c₁ c₂ order selected included
  have cut : (a ++ c₁).Nodup := List.nodup_append.mpr
    ⟨la.nodup (lp.nodup_iff.mp p.1), selected, fun i hi j hj => p.2.2 i (lp.mem_iff.mpr (la.subset hi)) j (included hj)⟩
  have rank := cornerConflictRank_eq_of_side_perms b base side (.refl a) order cut
    (fun i hi => leftSide i (lp.mem_iff.mpr (la.subset hi))) (fun j hj => rightSide j (included hj))
  simp only [conflictDeterminantWeight, order.length_eq, rank]

private theorem weight_block_diagonal (b : Braid) (base : Bool)
    (a₁ a₂ c₁ c₂ : List (Fin b.word.length))
    (zero₁₂ : ∀ i ∈ a₁, ∀ j ∈ c₂, cornerConflictEntry b base i j = false)
    (zero₂₁ : ∀ i ∈ a₂, ∀ j ∈ c₁, cornerConflictEntry b base i j = false)
    (bound₁ : 2 * cornerConflictRank b base a₁ c₁ ≤ a₁.length + c₁.length)
    (bound₂ : 2 * cornerConflictRank b base a₂ c₂ ≤ a₂.length + c₂.length) :
    conflictDeterminantWeight b base (a₁ ++ a₂) (c₁ ++ c₂) =
      conflictDeterminantWeight b base a₁ c₁ * conflictDeterminantWeight b base a₂ c₂ := by
  simp only [conflictDeterminantWeight, cornerConflictRank_block_diagonal b base a₁ a₂ c₁ c₂ zero₁₂ zero₂₁,
    List.length_append, Int.natCast_add, paritySign_add]
  split <;> split <;> split <;> first | rfl | (exfalso; omega) | simp

private theorem rank_le_half_size (b : Braid) (base side : Bool)
    (one : componentCount (cornerRows b.word base) = 1)
    {left right : List (Fin b.word.length)} (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side) :
    2 * cornerConflictRank b base left right ≤ left.length + right.length := by
  have count := corner_loop_switch_count_eq_conflict_rank b base side left right nd leftSide rightSide
  rw [one, List.length_append] at count
  have positive := componentCount_positive (rows b.word (switchedCode base (left ++ right)))
  omega

private theorem subsetSum_product (xs : List α) (ys : List β)
    (f : List α → Int) (g : List β → Int) :
    sumOverSubsets (fun a => sumOverSubsets (fun c => f a * g c) ys) xs =
      sumOverSubsets f xs * sumOverSubsets g ys := by
  simp only [subsetSum_mul]
  rw [Int.mul_comm, ← subsetSum_mul]
  exact subsetSum_congr xs (fun a _ => Int.mul_comm _ _)

/-- At a one-circle corner the determinant sum is multiplicative when
there are no conflict edges between the two blocks. -/
theorem conflictDeterminantSum_block_diagonal (b : Braid) (base side : Bool)
    (one : componentCount (cornerRows b.word base) = 1)
    (left₁ left₂ right₁ right₂ : List (Fin b.word.length))
    (nd : ((left₁ ++ left₂) ++ (right₁ ++ right₂)).Nodup)
    (leftSide : ∀ i ∈ left₁ ++ left₂, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right₁ ++ right₂, CornerLoop b base j ∧ crossingTag b base j = !side)
    (zero₁₂ : ∀ i ∈ left₁, ∀ j ∈ right₂, cornerConflictEntry b base i j = false)
    (zero₂₁ : ∀ i ∈ left₂, ∀ j ∈ right₁, cornerConflictEntry b base i j = false) :
    conflictDeterminantSum b base (left₁ ++ left₂) (right₁ ++ right₂) =
      conflictDeterminantSum b base left₁ right₁ * conflictDeterminantSum b base left₂ right₂ := by
  unfold conflictDeterminantSum
  simp only [subsetSum_append]
  apply Eq.trans (b := sumOverSubsets (fun a₁ => sumOverSubsets (fun a₂ =>
    sumOverSubsets (fun c₁ => sumOverSubsets (fun c₂ =>
      conflictDeterminantWeight b base a₁ c₁ * conflictDeterminantWeight b base a₂ c₂) right₂) right₁) left₂) left₁)
  · apply subsetSum_congr_sublist left₁
    intro a₁ la₁
    apply subsetSum_congr_sublist left₂
    intro a₂ la₂
    apply subsetSum_congr_sublist right₁
    intro c₁ rc₁
    apply subsetSum_congr_sublist right₂
    intro c₂ rc₂
    have leftSub₁ := la₁.trans (List.sublist_append_left left₁ left₂)
    have leftSub₂ := la₂.trans (List.sublist_append_right left₁ left₂)
    have rightSub₁ := rc₁.trans (List.sublist_append_left right₁ right₂)
    have rightSub₂ := rc₂.trans (List.sublist_append_right right₁ right₂)
    have bound₁ := rank_le_half_size b base side one ((leftSub₁.append rightSub₁).nodup nd)
      (fun i hi => leftSide i (leftSub₁.subset hi)) (fun j hj => rightSide j (rightSub₁.subset hj))
    have bound₂ := rank_le_half_size b base side one ((leftSub₂.append rightSub₂).nodup nd)
      (fun i hi => leftSide i (leftSub₂.subset hi)) (fun j hj => rightSide j (rightSub₂.subset hj))
    exact weight_block_diagonal b base a₁ a₂ c₁ c₂
      (fun i hi j hj => zero₁₂ i (la₁.subset hi) j (rc₂.subset hj))
      (fun i hi j hj => zero₂₁ i (la₂.subset hi) j (rc₁.subset hj)) bound₁ bound₂
  · rw [← subsetSum_product left₁ left₂]
    apply subsetSum_congr left₁
    intro a₁ _
    apply subsetSum_congr left₂
    intro a₂ _
    rw [Int.mul_comm, ← subsetSum_mul right₁]
    apply subsetSum_congr right₁
    intro c₁ _
    rw [subsetSum_mul, Int.mul_comm]

/-- A nonempty matrix with all entries true has rank one. If either
side is empty, the matrix has rank zero. -/
theorem cornerConflictRank_of_complete (b : Braid) (base : Bool)
    (left right : List (Fin b.word.length))
    (complete : ∀ i ∈ left, ∀ j ∈ right, cornerConflictEntry b base i j = true) :
    cornerConflictRank b base left right = if left = [] ∨ right = [] then 0 else 1 := by
  cases left with
  | nil =>
    simp only [eq_self, true_or, ite_true, cornerConflictRank]
    exact rankFrom_zero_of_spanned b base [] [] [] right (by simp)
      (fun _ _ => ⟨[], by simp, by simp⟩)
  | cons i left =>
    cases right with
    | nil => simp [cornerConflictRank, cornerConflictRankFrom]
    | cons j right =>
      have outside : ¬ CornerConflictColumnSpan b base (i :: left) [] j := by
        rintro ⟨used, subset, equal⟩
        have empty : used = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => List.not_mem_nil (subset hx)
        have value := equal i List.mem_cons_self
        rw [empty, xorSum, complete i List.mem_cons_self j List.mem_cons_self] at value
        contradiction
      simp only [cornerConflictRank, cornerConflictRankFrom, outside, ite_false,
        List.cons_ne_nil, List.nil_append, or_self]
      have tail : cornerConflictRankFrom b base (i :: left) [j] right = 0 := by
        apply rankFrom_zero_of_spanned b base (i :: left) [j] [j] right (by simp)
        intro x hx
        refine ⟨[j], by simp, fun k hk => ?_⟩
        simp [xorSum, complete k hk j List.mem_cons_self,
          complete k hk x (List.mem_cons_of_mem _ hx)]
      rw [tail]

private theorem weight_complete (b : Braid) (base : Bool)
    (a c : List (Fin b.word.length))
    (complete : ∀ i ∈ a, ∀ j ∈ c, cornerConflictEntry b base i j = true) :
    conflictDeterminantWeight b base a c =
      (if a.length = 0 then 1 else 0) * (if c.length = 0 then 1 else 0) -
      (if a.length = 1 then 1 else 0) * (if c.length = 1 then 1 else 0) := by
  rw [conflictDeterminantWeight, cornerConflictRank_of_complete b base a c complete]
  by_cases aNil : a = []
  · subst a
    simp [paritySign]
  by_cases cNil : c = []
  · subst c
    simp [paritySign]
  have ha : 0 < a.length := List.length_pos_iff.mpr aNil
  have hc : 0 < c.length := List.length_pos_iff.mpr cNil
  have pair : a.length + c.length = 2 ↔ a.length = 1 ∧ c.length = 1 := by omega
  by_cases aOne : a.length = 1 <;> by_cases cOne : c.length = 1 <;>
    simp [aNil, cNil, pair, aOne, cOne, paritySign] <;> omega

private theorem subsetSum_empty_count (xs : List α) :
    sumOverSubsets (fun chosen => if chosen.length = 0 then 1 else 0) xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOverSubsets, ih]
    simp only [List.length_cons, Nat.succ_ne_zero, ite_false, subsetSum_zero, Int.add_zero]

private theorem subsetSum_singleton_count (xs : List α) :
    sumOverSubsets (fun chosen => if chosen.length = 1 then 1 else 0) xs = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOverSubsets, ih]
    simp only [List.length_cons, Nat.succ.injEq, subsetSum_empty_count, Int.natCast_succ]

private theorem subsetSum_sub (xs : List α) (f g : List α → Int) :
    sumOverSubsets (fun l => f l - g l) xs = sumOverSubsets f xs - sumOverSubsets g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih => simp only [sumOverSubsets, ih]; omega

/-- A complete bipartite block contributes one minus its number of edges
to the determinant. -/
theorem conflictDeterminantSum_complete (b : Braid) (base : Bool)
    (left right : List (Fin b.word.length))
    (complete : ∀ i ∈ left, ∀ j ∈ right, cornerConflictEntry b base i j = true) :
    conflictDeterminantSum b base left right = 1 - (left.length : Int) * right.length := by
  unfold conflictDeterminantSum
  have weights : sumOverSubsets (fun a => sumOverSubsets (conflictDeterminantWeight b base a) right) left =
      sumOverSubsets (fun a => sumOverSubsets (fun c =>
        (if a.length = 0 then 1 else 0) * (if c.length = 0 then 1 else 0) -
        (if a.length = 1 then 1 else 0) * (if c.length = 1 then 1 else 0)) right) left := by
    apply subsetSum_congr left
    intro a la
    apply subsetSum_congr right
    intro c rc
    exact weight_complete b base a c (fun i hi j hj => complete i (la hi) j (rc hj))
  rw [weights]
  simp only [subsetSum_sub, subsetSum_product, subsetSum_empty_count, subsetSum_singleton_count, Int.one_mul]

private theorem abs_factors_of_unit {x y : Int} (unit : (x * y).natAbs = 1) :
    x.natAbs = 1 ∧ y.natAbs = 1 := by
  rw [Int.natAbs_mul] at unit
  exact ⟨Nat.eq_one_of_mul_eq_one_right unit, Nat.eq_one_of_mul_eq_one_left unit⟩

/-- Each disconnected block of a unit-Jones all-loop corner has
unit determinant. -/
theorem unit_conflictDeterminantSum_blocks (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient)
    (left₁ left₂ right₁ right₂ : List (Fin b.word.length))
    (lp : (cornerLoopSide b base side).Perm (left₁ ++ left₂))
    (rp : (cornerLoopSide b base (!side)).Perm (right₁ ++ right₂))
    (zero₁₂ : ∀ i ∈ left₁, ∀ j ∈ right₂, cornerConflictEntry b base i j = false)
    (zero₂₁ : ∀ i ∈ left₂, ∀ j ∈ right₁, cornerConflictEntry b base i j = false) :
    (conflictDeterminantSum b base left₁ right₁).natAbs = 1 ∧
      (conflictDeterminantSum b base left₂ right₂).natAbs = 1 := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have nd := (all_loops_side_partition b base side allLoops).nodup_iff.mpr (List.nodup_finRange _)
  have one := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have rearrange := conflictDeterminantSum_perm b base side lp rp nd
    (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp)
  have factor := conflictDeterminantSum_block_diagonal b base side one left₁ left₂ right₁ right₂
    ((lp.append rp).nodup_iff.mp nd) (fun _ h => mem_cornerLoopSide.mp (lp.mem_iff.mpr h))
    (fun _ h => mem_cornerLoopSide.mp (rp.mem_iff.mpr h)) zero₁₂ zero₂₁
  have scalar := unit_conflict_determinant b knot base side allLoops unit
  change conflictDeterminantSum b base left right = 1 ∨ conflictDeterminantSum b base left right = -1 at scalar
  rw [rearrange, factor] at scalar
  exact abs_factors_of_unit (Int.natAbs_eq_iff.mpr scalar)

/-- If the complete bipartite determinant is a unit, the two positive
side sizes are one and two. -/
theorem complete_conflict_block_sizes_of_unit (left right : Nat) (leftPos : 0 < left) (rightPos : 0 < right)
    (unit : (1 - (left : Int) * right).natAbs = 1) :
    (left = 1 ∧ right = 2) ∨ (left = 2 ∧ right = 1) := by
  have prodPos := Nat.mul_pos leftPos rightPos
  have castProd : ((left * right : Nat) : Int) = (left : Int) * right := Int.natCast_mul _ _
  have signed := Int.natAbs_eq_iff.mp unit
  rw [← castProd] at signed
  have edges : left * right = 2 := by omega
  by_cases one : left = 1
  · exact .inl ⟨one, by simpa [one] using edges⟩
  · have small := Nat.mul_le_mul_right right (show 2 ≤ left by omega)
    rw [edges] at small
    have rightOne : right = 1 := by omega
    exact .inr ⟨by simpa [rightOne] using edges, rightOne⟩

/-- A nonempty isolated complete bipartite component must have exactly
three crossings, with one on one side and two on the other. -/
theorem unit_complete_conflict_component_sizes (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient)
    (left₁ left₂ right₁ right₂ : List (Fin b.word.length))
    (lp : (cornerLoopSide b base side).Perm (left₁ ++ left₂))
    (rp : (cornerLoopSide b base (!side)).Perm (right₁ ++ right₂))
    (zero₁₂ : ∀ i ∈ left₁, ∀ j ∈ right₂, cornerConflictEntry b base i j = false)
    (zero₂₁ : ∀ i ∈ left₂, ∀ j ∈ right₁, cornerConflictEntry b base i j = false)
    (complete : ∀ i ∈ left₁, ∀ j ∈ right₁, cornerConflictEntry b base i j = true)
    (leftPos : 0 < left₁.length) (rightPos : 0 < right₁.length) :
    (left₁.length = 1 ∧ right₁.length = 2) ∨ (left₁.length = 2 ∧ right₁.length = 1) := by
  have determinant := (unit_conflictDeterminantSum_blocks b knot base side allLoops unit
    left₁ left₂ right₁ right₂ lp rp zero₁₂ zero₂₁).1
  rw [conflictDeterminantSum_complete b base left₁ right₁ complete] at determinant
  exact complete_conflict_block_sizes_of_unit left₁.length right₁.length leftPos rightPos determinant

/-- A column whose neighbors have no other column neighbors must have
exactly two neighbors in a unit-Jones all-loop corner. -/
theorem unit_conflict_column_private_neighbors (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient)
    {j : Fin b.word.length} (hj : j ∈ cornerLoopSide b base (!side))
    (nonzero : ∃ i ∈ cornerLoopSide b base side, cornerConflictEntry b base i j = true)
    (isolated : ∀ i ∈ cornerLoopSide b base side, cornerConflictEntry b base i j = true →
      ∀ k ∈ (cornerLoopSide b base (!side)).erase j, cornerConflictEntry b base i k = false) :
    ((cornerLoopSide b base side).filter (fun i => cornerConflictEntry b base i j)).length = 2 := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  let adjacent := fun i => cornerConflictEntry b base i j
  let neighbors := left.filter adjacent
  let others := left.filter (fun i => !adjacent i)
  have lp : left.Perm (neighbors ++ others) := (List.filter_append_perm adjacent left).symm
  have rp : right.Perm ([j] ++ right.erase j) := List.perm_cons_erase hj
  have positive : 0 < neighbors.length := by
    obtain ⟨i, hi, edge⟩ := nonzero
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hi, edge⟩)
  have sizes := unit_complete_conflict_component_sizes b knot base side allLoops unit
    neighbors others [j] (right.erase j) lp rp
    (fun i hi => isolated i (List.mem_filter.mp hi).1 (List.mem_filter.mp hi).2)
    (fun i hi k hk => by
      have off := (List.mem_filter.mp hi).2
      simpa [adjacent, List.mem_singleton.mp hk] using off)
    (fun i hi k hk => by simpa [adjacent, List.mem_singleton.mp hk] using (List.mem_filter.mp hi).2)
    positive (by simp)
  simpa using sizes

end Jones.Khovanov.Adequacy
