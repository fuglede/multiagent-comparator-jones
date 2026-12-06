import Proofs.SplitConflictRank
import Proofs.CornerLoopMergePattern

/-! Recover a conflict matrix of rank two from a nonzero two-by-two minor. -/
namespace Jones.Khovanov.Adequacy

open scoped Classical

/-- The dot product of two binary pairs. -/
def binaryPairDot (a b : Bool × Bool) : Bool := (a.1 && b.1) ^^ (a.2 && b.2)

/-- Each nonzero row type misses exactly one nonzero column type. -/
theorem binaryPairDot_eq_true_iff (a b : Bool × Bool) :
    binaryPairDot a b = true ↔ a ≠ (false, false) ∧ b ≠ (false, false) ∧ b ≠ (a.2, a.1) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

/-- The adjugate of a binary two-by-two matrix applied to a column.
For a nonzero determinant this operation is the inverse. -/
def inverseBinaryPair (a b c d : Bool) (x : Bool × Bool) : Bool × Bool :=
  (binaryPairDot (d, b) x, binaryPairDot (c, a) x)

private theorem inverseBinaryPair_mul (a b c d x y : Bool)
    (pivot : ((a && d) ^^ (b && c)) = true) :
    inverseBinaryPair a b c d (binaryPairDot (a, b) (x, y), binaryPairDot (c, d) (x, y)) = (x, y) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;>
    simp_all [binaryPairDot, inverseBinaryPair]

private theorem dot_toggle_first (a b x y : Bool) :
    (a ^^ binaryPairDot (a, b) (x, y)) = binaryPairDot (a, b) (true ^^ x, false ^^ y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

private theorem dot_toggle_second (a b x y : Bool) :
    (b ^^ binaryPairDot (a, b) (x, y)) = binaryPairDot (a, b) (false ^^ x, true ^^ y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

private theorem two_column_xorSum {α : Type} [DecidableEq α] (f : α → Bool) {u v : α} (distinct : u ≠ v)
    (used : List α) (subset : used ⊆ [u, v]) :
    xorSum f used = binaryPairDot (f u, f v)
      (xorSum (fun j => decide (j = u)) used, xorSum (fun j => decide (j = v)) used) := by
  induction used with
  | nil => simp [xorSum, binaryPairDot]
  | cons j rest ih =>
    have tail : rest ⊆ [u, v] := fun _ h => subset (List.mem_cons_of_mem _ h)
    have casesJ : j = u ∨ j = v := by simpa using subset (List.mem_cons_self (a := j) (l := rest))
    rcases casesJ with head | head
    · subst j
      simp only [xorSum, ih tail, decide_true, decide_eq_false distinct]
      exact dot_toggle_first _ _ _ _
    · subst j
      simp only [xorSum, ih tail, decide_true, decide_eq_false (Ne.symm distinct)]
      exact dot_toggle_second _ _ _ _

private theorem xorSum_false_on_used {α : Type} (f : α → Bool) (used : List α)
    (zero : ∀ i ∈ used, f i = false) : xorSum f used = false := by
  induction used with
  | nil => rfl
  | cons i used ih =>
    rw [xorSum, zero i List.mem_cons_self, ih (fun j h => zero j (List.mem_cons_of_mem _ h))]
    rfl

/-- Read a row at the two pivot columns. -/
noncomputable def cornerConflictRowPair (b : Braid) (base : Bool) (u v k : Fin b.word.length) : Bool × Bool :=
  (cornerConflictEntry b base k u, cornerConflictEntry b base k v)

/-- Express the measurements of a column at the pivot rows in the basis
of the two pivot columns. -/
noncomputable def cornerConflictColumnPair (b : Braid) (base : Bool)
    (i j u v x : Fin b.word.length) : Bool × Bool :=
  inverseBinaryPair (cornerConflictEntry b base i u) (cornerConflictEntry b base i v)
    (cornerConflictEntry b base j u) (cornerConflictEntry b base j v)
    (cornerConflictEntry b base i x, cornerConflictEntry b base j x)

private theorem two_pivot_columns_distinct (b : Braid) (base : Bool) {i j u v : Fin b.word.length}
    (pivot : cornerConflictMinor b base i j u v = true) : u ≠ v := by
  intro same
  subst v
  simp [cornerConflictMinor] at pivot

private theorem two_pivot_column_pairs (b : Braid) (base : Bool) {i j u v : Fin b.word.length}
    (pivot : cornerConflictMinor b base i j u v = true) :
    cornerConflictColumnPair b base i j u v u = (true, false) ∧
    cornerConflictColumnPair b base i j u v v = (false, true) := by
  have invertible : ((cornerConflictEntry b base i u && cornerConflictEntry b base j v) ^^
      (cornerConflictEntry b base i v && cornerConflictEntry b base j u)) = true := pivot
  constructor
  · simpa [cornerConflictColumnPair, binaryPairDot] using inverseBinaryPair_mul _ _ _ _ true false invertible
  · simpa [cornerConflictColumnPair, binaryPairDot] using inverseBinaryPair_mul _ _ _ _ false true invertible

private theorem cornerConflictColumnPair_eq_used (b : Braid) (base : Bool) {i j u v x : Fin b.word.length}
    (used : List (Fin b.word.length)) (subset : used ⊆ [u, v])
    (pivot : cornerConflictMinor b base i j u v = true)
    (rowI : xorSum (cornerConflictEntry b base i) used = cornerConflictEntry b base i x)
    (rowJ : xorSum (cornerConflictEntry b base j) used = cornerConflictEntry b base j x) :
    cornerConflictColumnPair b base i j u v x =
      (xorSum (fun w => decide (w = u)) used, xorSum (fun w => decide (w = v)) used) := by
  let m := cornerConflictEntry b base
  have invertible : ((m i u && m j v) ^^ (m i v && m j u)) = true := pivot
  have distinct := two_pivot_columns_distinct b base pivot
  have hi := two_column_xorSum (m i) distinct used subset
  have hj := two_column_xorSum (m j) distinct used subset
  unfold cornerConflictColumnPair
  rw [← rowI, ← rowJ]
  change inverseBinaryPair (m i u) (m i v) (m j u) (m j v) (xorSum (m i) used, xorSum (m j) used) = _
  rw [hi, hj]
  exact inverseBinaryPair_mul _ _ _ _ _ _ invertible

/-- Once there is a nonzero pivot minor, membership in the span of its
two columns is precisely agreement with the dot product of the pairs. -/
theorem cornerConflictSpan_pair_iff (b : Braid) (base : Bool) (left : List (Fin b.word.length))
    {i j u v x : Fin b.word.length} (hi : i ∈ left) (hj : j ∈ left)
    (pivot : cornerConflictMinor b base i j u v = true) :
    CornerConflictColumnSpan b base left [u, v] x ↔ ∀ k ∈ left,
      cornerConflictEntry b base k x = binaryPairDot (cornerConflictRowPair b base u v k)
        (cornerConflictColumnPair b base i j u v x) := by
  let value := cornerConflictEntry b base
  let rows := cornerConflictRowPair b base u v
  have distinct := two_pivot_columns_distinct b base pivot
  constructor
  · rintro ⟨used, subset, equal⟩
    have coords := cornerConflictColumnPair_eq_used b base used subset pivot (equal i hi) (equal j hj)
    intro k hk
    rw [coords, ← equal k hk]
    exact two_column_xorSum (value k) distinct used subset
  · intro equal
    let c := cornerConflictColumnPair b base i j u v x
    let used := (if c.1 then [u] else []) ++ (if c.2 then [v] else [])
    have present : used ⊆ [u, v] := by
      intro k hk
      rcases List.mem_append.mp hk with h | h
      · cases q : c.1 <;> simp [q] at h
        simp [h]
      · cases q : c.2 <;> simp [q] at h
        simp [h]
    refine ⟨used, present, fun k hk => ?_⟩
    rw [equal k hk]
    change xorSum (value k) used = binaryPairDot (rows k) c
    cases h₁ : c.1 <;> cases h₂ : c.2 <;> simp [used, rows, value, cornerConflictRowPair, binaryPairDot, h₁, h₂, xorSum]

private theorem pivot_columns_independent (b : Braid) (base : Bool) (left : List (Fin b.word.length))
    {i j u v : Fin b.word.length} (hi : i ∈ left) (hj : j ∈ left)
    (pivot : cornerConflictMinor b base i j u v = true) :
    ¬ CornerConflictColumnSpan b base left [] u ∧ ¬ CornerConflictColumnSpan b base left [u] v := by
  have distinct := two_pivot_columns_distinct b base pivot
  have columns := two_pivot_column_pairs b base pivot
  constructor
  · rintro ⟨used, subset, equal⟩
    have empty : used = [] := List.eq_nil_iff_forall_not_mem.mpr fun w h => List.not_mem_nil (subset h)
    subst used
    have coordinates := cornerConflictColumnPair_eq_used b base [] (by simp) pivot (equal i hi) (equal j hj)
    rw [columns.1] at coordinates
    exact Bool.noConfusion (congrArg Prod.fst coordinates)
  · rintro ⟨used, subset, equal⟩
    have col : used ⊆ [u, v] := fun w h => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp (subset h)))
    have coordinates := cornerConflictColumnPair_eq_used b base used col pivot (equal i hi) (equal j hj)
    have zero := xorSum_false_on_used (fun w => decide (w = v)) used
      (fun w h => decide_eq_false (fun same => distinct ((List.mem_singleton.mp (subset h)).symm.trans same)))
    rw [columns.2, zero] at coordinates
    exact Bool.noConfusion (congrArg Prod.snd coordinates)

private theorem perm_with_prefix {α : Type} [DecidableEq α] (first all : List α)
    (firstND : first.Nodup) (allND : all.Nodup) (subset : first ⊆ all) :
    (first ++ all.filter (fun x => !decide (x ∈ first))).Perm all := by
  let present := fun x => decide (x ∈ first)
  have picked : first.Perm (all.filter present) := by
    apply (List.perm_ext_iff_of_nodup firstND (allND.filter _)).mpr
    intro a
    simp only [List.mem_filter, present, decide_eq_true_eq]
    exact ⟨fun h => ⟨subset h, h⟩, And.right⟩
  exact (picked.append_right _).trans (List.filter_append_perm present all)

private theorem rankFrom_zero_of_spanned (b : Braid) (base : Bool) (left basis available pending : List (Fin b.word.length))
    (kept : basis ⊆ available) (spanned : ∀ x ∈ pending, CornerConflictColumnSpan b base left basis x) :
    cornerConflictRankFrom b base left available pending = 0 := by
  induction pending generalizing available with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨used, subset, equal⟩ := spanned x List.mem_cons_self
    have span : CornerConflictColumnSpan b base left available x := ⟨used, fun _ h => kept (subset h), equal⟩
    rw [cornerConflictRankFrom, ite_eq_left span, Nat.zero_add]
    exact ih _ (fun _ h => List.mem_append_left _ (kept h)) (fun y h => spanned y (List.mem_cons_of_mem _ h))

private theorem rank_cons_pivot (b : Braid) (base : Bool) (left tail : List (Fin b.word.length))
    {i j u v : Fin b.word.length} (hi : i ∈ left) (hj : j ∈ left)
    (pivot : cornerConflictMinor b base i j u v = true) :
    cornerConflictRank b base left (u :: v :: tail) =
      2 + cornerConflictRankFrom b base left [u, v] tail := by
  obtain ⟨noU, noV⟩ := pivot_columns_independent b base left hi hj pivot
  simp only [cornerConflictRank, cornerConflictRankFrom, List.nil_append, List.singleton_append,
    ite_eq_right noU, ite_eq_right noV]
  omega

/-- Restricting the two sides can only lower the conflict rank. -/
theorem cornerConflictRank_mono (b : Braid) (base side : Bool)
    {left right chosenLeft chosenRight : List (Fin b.word.length)} (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (leftSub : chosenLeft.Sublist left) (rightSub : chosenRight.Sublist right) :
    cornerConflictRank b base chosenLeft chosenRight ≤ cornerConflictRank b base left right := by
  let chosen := chosenLeft ++ chosenRight
  let rest := (left ++ right).filter (fun x => !decide (x ∈ chosen))
  have sub := leftSub.append rightSub
  have chosenND := sub.nodup nd
  have prefixOrder : (chosen ++ rest).Perm (left ++ right) := perm_with_prefix _ _ chosenND nd sub.subset
  have order : (rest ++ chosen).Perm (left ++ right) := List.perm_append_comm.trans prefixOrder
  have length := order.length_eq
  have extra := extra_switches_bound b.word base chosen rest
  rw [switched_of_perm base order] at extra
  have whole := corner_loop_switch_count_eq_conflict_rank b base side left right nd leftSide rightSide
  have selected := corner_loop_switch_count_eq_conflict_rank b base side chosenLeft chosenRight chosenND
    (fun k h => leftSide k (leftSub.subset h)) (fun k h => rightSide k (rightSub.subset h))
  simp only [chosen, List.length_append] at length extra whole selected
  omega

theorem cornerConflictRank_ge_two_of_pivot (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    {i j u v : Fin b.word.length} (hi : i ∈ left) (hj : j ∈ left) (hu : u ∈ right) (hv : v ∈ right)
    (pivot : cornerConflictMinor b base i j u v = true) : 2 ≤ cornerConflictRank b base left right := by
  have ndRight := (List.nodup_append.mp nd).2.1
  have pairND : ([u, v] : List (Fin b.word.length)).Nodup := by
    simp [two_pivot_columns_distinct b base pivot]
  have subset : ([u, v] : List (Fin b.word.length)) ⊆ right := by
    intro x h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> assumption
  let tail := right.filter (fun x => !decide (x ∈ [u, v]))
  have order : (u :: v :: tail).Perm right := perm_with_prefix _ _ pairND ndRight subset
  rw [cornerConflictRank_eq_of_side_perms b base side (List.Perm.refl left) order.symm nd leftSide rightSide,
    rank_cons_pivot b base left _ hi hj pivot]
  omega

theorem cornerConflictRank_pos_iff_true_entry (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side) :
    0 < cornerConflictRank b base left right ↔ ∃ i ∈ left, ∃ j ∈ right, cornerConflictEntry b base i j = true := by
  constructor
  · intro positive
    apply Classical.byContradiction
    intro noEdge
    have span (j) (hj : j ∈ right) : CornerConflictColumnSpan b base left [] j := by
      refine ⟨[], by simp, fun i hi => ?_⟩
      exact (Bool.eq_false_iff.mpr (fun h => noEdge ⟨i, hi, j, hj, h⟩)).symm
    have zero := rankFrom_zero_of_spanned b base left [] [] right (fun _ h => h) span
    exact (Nat.ne_of_gt positive) zero
  · rintro ⟨i, hi, j, hj, edge⟩
    have outside : ¬ CornerConflictColumnSpan b base left [] j := by
      rintro ⟨used, subset, equal⟩
      have empty : used = [] := List.eq_nil_iff_forall_not_mem.mpr fun w h => List.not_mem_nil (subset h)
      have atRow := equal i hi
      rw [empty, xorSum, edge] at atRow
      contradiction
    let tail := right.filter (fun x => !decide (x ∈ [j]))
    have take : ([j] : List (Fin b.word.length)) ⊆ right := fun _ h => (List.mem_singleton.mp h).symm ▸ hj
    have order : (j :: tail).Perm right := perm_with_prefix _ _ (by simp) (List.nodup_append.mp nd).2.1 take
    rw [cornerConflictRank_eq_of_side_perms b base side (List.Perm.refl left) order.symm nd leftSide rightSide]
    simp only [cornerConflictRank, cornerConflictRankFrom, ite_eq_right outside]
    omega

/-- With a nonzero pivot minor, rank two is equivalent to the two pivot
columns spanning every column. -/
theorem cornerConflictRank_eq_two_iff_span_pivot (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    {i j u v : Fin b.word.length} (hi : i ∈ left) (hj : j ∈ left) (hu : u ∈ right) (hv : v ∈ right)
    (pivot : cornerConflictMinor b base i j u v = true) :
    cornerConflictRank b base left right = 2 ↔ ∀ x ∈ right, CornerConflictColumnSpan b base left [u, v] x := by
  have rightND := (List.nodup_append.mp nd).2.1
  have uv := two_pivot_columns_distinct b base pivot
  have pairND : ([u, v] : List (Fin b.word.length)).Nodup := by simp [uv]
  have pairSubset : ([u, v] : List (Fin b.word.length)) ⊆ right := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> assumption
  have basisSpan {x : Fin b.word.length} (h : x ∈ [u, v]) : CornerConflictColumnSpan b base left [u, v] x :=
    ⟨[x], fun _ hx => (List.mem_singleton.mp hx).symm ▸ h, fun _ _ => by simp [xorSum]⟩
  constructor
  · intro rank x hx
    by_cases xu : x = u
    · subst x
      exact basisSpan (by simp)
    by_cases xv : x = v
    · subst x
      exact basisSpan (by simp)
    have tripleND : ([u, v, x] : List (Fin b.word.length)).Nodup := by simp [uv, Ne.symm xu, Ne.symm xv]
    have tripleSubset : ([u, v, x] : List (Fin b.word.length)) ⊆ right := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    let tail := right.filter (fun y => !decide (y ∈ [u, v, x]))
    have order : (u :: v :: x :: tail).Perm right := perm_with_prefix _ _ tripleND rightND tripleSubset
    rw [cornerConflictRank_eq_of_side_perms b base side (List.Perm.refl left) order.symm nd leftSide rightSide,
      rank_cons_pivot b base left _ hi hj pivot] at rank
    apply Classical.byContradiction
    intro outside
    rw [cornerConflictRankFrom, ite_eq_right outside] at rank
    omega
  · intro span
    let tail := right.filter (fun y => !decide (y ∈ [u, v]))
    have order : (u :: v :: tail).Perm right := perm_with_prefix _ _ pairND rightND pairSubset
    rw [cornerConflictRank_eq_of_side_perms b base side (List.Perm.refl left) order.symm nd leftSide rightSide,
      rank_cons_pivot b base left _ hi hj pivot, rankFrom_zero_of_spanned b base left [u, v] [u, v] tail
        (fun _ h => h) (fun x h => span x (List.mem_filter.mp h).1)]

/-- A nonzero pivot minor fixes coordinates for the whole matrix. The
matrix has rank two exactly when each entry is the dot product of its
row and column coordinates. -/
theorem cornerConflictRank_eq_two_iff_binary_pairs (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    {i j u v : Fin b.word.length} (hi : i ∈ left) (hj : j ∈ left) (hu : u ∈ right) (hv : v ∈ right)
    (pivot : cornerConflictMinor b base i j u v = true) :
    cornerConflictRank b base left right = 2 ↔ ∀ k ∈ left, ∀ x ∈ right,
      cornerConflictEntry b base k x = binaryPairDot (cornerConflictRowPair b base u v k)
        (cornerConflictColumnPair b base i j u v x) := by
  rw [cornerConflictRank_eq_two_iff_span_pivot b base side left right nd leftSide rightSide hi hj hu hv pivot]
  exact ⟨fun h k hk x hx => (cornerConflictSpan_pair_iff b base left hi hj pivot).mp (h x hx) k hk,
    fun h x hx => (cornerConflictSpan_pair_iff b base left hi hj pivot).mpr (fun k hk => h k hk x hx)⟩

private theorem cornerConflictMinor_column_tags (b : Braid) (base : Bool) {i j u v : Fin b.word.length}
    (same : crossingTag b base i = crossingTag b base j) (pivot : cornerConflictMinor b base i j u v = true) :
    crossingTag b base u ≠ crossingTag b base i ∧ crossingTag b base v ≠ crossingTag b base i := by
  have zero {x y : Fin b.word.length} (h : crossingTag b base x = crossingTag b base y) :
      ¬ CornerLoopConflict b base x y := fun edge => cornerLoopConflict_different_tags edge h
  constructor
  · intro tag
    have iu := zero tag.symm
    have ju := zero (same.symm.trans tag.symm)
    simp [cornerConflictMinor, iu, ju] at pivot
  · intro tag
    have iv := zero tag.symm
    have jv := zero (same.symm.trans tag.symm)
    simp [cornerConflictMinor, iv, jv] at pivot

private theorem cornerConflictMinor_transpose (b : Braid) (base : Bool) (i j u v : Fin b.word.length) :
    cornerConflictMinor b base u v i j = cornerConflictMinor b base i j u v := by
  simp only [cornerConflictMinor, cornerLoopConflict_symm b base u i, cornerLoopConflict_symm b base v j,
    cornerLoopConflict_symm b base v i, cornerLoopConflict_symm b base u j,
    Bool.and_comm (decide (CornerLoopConflict b base j u)) (decide (CornerLoopConflict b base i v))]

/-- Any all-loop conflict submatrix of rank at least two has a pivot
minor with rows on the specified left and columns on the specified right. -/
theorem exists_cornerConflictMinor_of_rank_ge_two (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (rank : 2 ≤ cornerConflictRank b base left right) :
    ∃ i ∈ left, ∃ j ∈ left, ∃ u ∈ right, ∃ v ∈ right, cornerConflictMinor b base i j u v = true := by
  have count := corner_loop_switch_count_eq_conflict_rank b base side left right nd leftSide rightSide
  have loops (a) (ha : a ∈ left ++ right) : CornerLoop b base a :=
    (List.mem_append.mp ha).elim (fun h => (leftSide a h).1) (fun h => (rightSide a h).1)
  have witness := (corner_loops_two_merges_iff_nonzero_minor b base _ nd loops).mpr (by omega)
  obtain ⟨i, j, u, v, selected, _, same, pivot⟩ := witness
  have ei : i ∈ left ++ right := selected (by simp)
  have ej : j ∈ left ++ right := selected (by simp)
  have eu : u ∈ left ++ right := selected (by simp)
  have ev : v ∈ left ++ right := selected (by simp)
  have sides := cornerConflictMinor_column_tags b base same pivot
  have onLeft {a} (h : a ∈ left ++ right) (tag : crossingTag b base a = side) : a ∈ left := by
    rcases List.mem_append.mp h with hl | hr
    · exact hl
    have no : side = !side := tag.symm.trans (rightSide a hr).2
    cases side <;> contradiction
  have onRight {a} (h : a ∈ left ++ right) (tag : crossingTag b base a ≠ side) : a ∈ right :=
    (List.mem_append.mp h).elim (fun hl => (tag (leftSide a hl).2).elim) id
  by_cases onSide : crossingTag b base i = side
  · exact ⟨i, onLeft ei onSide, j, onLeft ej (same.symm.trans onSide),
      u, onRight eu (fun h => sides.1 (h.trans onSide.symm)),
      v, onRight ev (fun h => sides.2 (h.trans onSide.symm)), pivot⟩
  · have eq (a c d : Bool) (hac : a ≠ c) (hdc : d ≠ c) : a = d := by
      cases a <;> cases c <;> cases d <;> first | rfl | exact (hac rfl).elim | exact (hdc rfl).elim
    exact ⟨u, onLeft eu (eq _ _ _ sides.1 (Ne.symm onSide)), v, onLeft ev (eq _ _ _ sides.2 (Ne.symm onSide)),
      i, onRight ei onSide, j, onRight ej (fun h => onSide (same.trans h)),
      (cornerConflictMinor_transpose b base i j u v).trans pivot⟩

/-- A rank-two all-loop conflict matrix has a presentation using just two
bits at each vertex and the binary dot product. -/
theorem cornerConflictRank_two_has_binary_pairs (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (rank : cornerConflictRank b base left right = 2) :
    ∃ i ∈ left, ∃ j ∈ left, ∃ u ∈ right, ∃ v ∈ right,
      cornerConflictMinor b base i j u v = true ∧ ∀ k ∈ left, ∀ x ∈ right,
      cornerConflictEntry b base k x = binaryPairDot (cornerConflictRowPair b base u v k)
        (cornerConflictColumnPair b base i j u v x) := by
  obtain ⟨i, hi, j, hj, u, hu, v, hv, pivot⟩ :=
    exists_cornerConflictMinor_of_rank_ge_two b base side left right nd leftSide rightSide (Nat.le_of_eq rank.symm)
  exact ⟨i, hi, j, hj, u, hu, v, hv, pivot,
    (cornerConflictRank_eq_two_iff_binary_pairs b base side left right nd leftSide rightSide hi hj hu hv pivot).mp rank⟩

/-- The nonzero types of a rank-two conflict matrix are obtained from
the six-cycle on three types per side, by dropping unused types and
giving each retained type its crossing multiplicity. -/
theorem cornerConflictRank_two_type_graph (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (rank : cornerConflictRank b base left right = 2) :
    ∃ row column : Fin b.word.length → Bool × Bool, ∀ k ∈ left, ∀ x ∈ right,
      CornerLoopConflict b base k x ↔ row k ≠ (false, false) ∧ column x ≠ (false, false) ∧
        column x ≠ ((row k).2, (row k).1) := by
  obtain ⟨i, _, j, _, u, _, v, _, _, entries⟩ :=
    cornerConflictRank_two_has_binary_pairs b base side left right nd leftSide rightSide rank
  refine ⟨cornerConflictRowPair b base u v, cornerConflictColumnPair b base i j u v, fun k hk x hx => ?_⟩
  have flag : CornerLoopConflict b base k x ↔ cornerConflictEntry b base k x = true := by
    simp [cornerConflictEntry]
  rw [flag, entries k hk x hx, binaryPairDot_eq_true_iff]

end Jones.Khovanov.Adequacy
