import Proofs.AllLoopCornerExcess
import Proofs.SplitConflictRankTwoEuler

/-! Read the shifted endpoint from the occupied types of a rank-two conflict graph. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube
open scoped Classical

def signedSubsetSum (f : List α → Int) (xs : List α) : Int :=
  sumOverSubsets (fun chosen => paritySign (chosen.length : Int) * f chosen) xs

theorem signedSubsetSum_cons (f : List α → Int) (x : α) (xs : List α) :
    signedSubsetSum f (x :: xs) = signedSubsetSum f xs - signedSubsetSum (fun chosen => f (x :: chosen)) xs := by
  unfold signedSubsetSum
  simp only [sumOverSubsets, List.length_cons, Int.natCast_add, Int.natCast_one, paritySign_add_one, Int.neg_mul]
  rw [Int.sub_eq_add_neg, ← Int.neg_one_mul (sumOverSubsets (fun chosen => paritySign (chosen.length : Int) * f (x :: chosen)) xs),
    ← subsetSum_mul]
  congr 1
  apply subsetSum_congr xs
  intro chosen _
  simp only [Int.neg_one_mul]

theorem signedSubsetSum_perm {xs ys : List α} (perm : xs.Perm ys) (f : List α → Int)
    (same : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → f xs = f ys) :
    signedSubsetSum f xs = signedSubsetSum f ys := by
  apply subsetSum_perm perm
  intro a b p
  rw [p.length_eq, same (fun _ => p.mem_iff)]

private theorem signedSubsetSum_cons_duplicate [BEq α] [LawfulBEq α] (f : List α → Int) (x : α) (xs : List α)
    (present : x ∈ xs) (same : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → f xs = f ys) :
    signedSubsetSum f (x :: xs) = signedSubsetSum f xs := by
  rw [signedSubsetSum_cons, ← signedSubsetSum_perm (List.perm_cons_erase present).symm (fun chosen => f (x :: chosen))
      (fun p => same (fun y => by simp only [List.mem_cons]; exact or_congr_right (p y))), signedSubsetSum_cons]
  have indifferent (chosen : List α) : f (x :: x :: chosen) = f (x :: chosen) :=
    same (fun y => by simp [List.mem_cons])
  simp only [indifferent, Int.sub_self, Int.sub_zero]

private theorem signedSubsetSum_append_absorb [BEq α] [LawfulBEq α] (f : List α → Int) (xs ys : List α)
    (contained : xs ⊆ ys) (same : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → f xs = f ys) :
    signedSubsetSum f (xs ++ ys) = signedSubsetSum f ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, signedSubsetSum_cons_duplicate f x _
      (List.mem_append_right _ (contained List.mem_cons_self)) same]
    exact ih (fun _ h => contained (List.mem_cons_of_mem _ h))

private theorem signedSubsetSum_eq_of_support [BEq α] [LawfulBEq α] (f : List α → Int) (xs ys : List α)
    (support : ∀ x, x ∈ xs ↔ x ∈ ys) (same : ∀ {xs ys : List α}, (∀ x, x ∈ xs ↔ x ∈ ys) → f xs = f ys) :
    signedSubsetSum f xs = signedSubsetSum f ys := by
  calc
    _ = signedSubsetSum f (ys ++ xs) := (signedSubsetSum_append_absorb f ys xs (fun _ h => (support _).mpr h) same).symm
    _ = signedSubsetSum f (xs ++ ys) := signedSubsetSum_perm List.perm_append_comm f same
    _ = _ := signedSubsetSum_append_absorb f xs ys (fun _ h => (support _).mp h) same

/-- The selected row types cover every column by a nonzero dot product. -/
def binaryPairCovers (left right : List (Bool × Bool)) : Bool :=
  right.all fun c => left.any fun r => binaryPairDot r c

private theorem binaryPairCovers_eq_true (left right : List (Bool × Bool)) :
    binaryPairCovers left right = true ↔ ∀ c ∈ right, ∃ r ∈ left, binaryPairDot r c = true := by
  simp [binaryPairCovers, List.all_eq_true, List.any_eq_true]

/-- Alternating count of the left selections whose types cover the right. -/
def binaryPairSignedCoverSum (left right : List (Bool × Bool)) : Int :=
  signedSubsetSum (fun chosen => if binaryPairCovers chosen right then 1 else 0) left

theorem binaryPairSignedCoverSum_eq_of_support {left left' right right' : List (Bool × Bool)}
    (l : ∀ p, p ∈ left ↔ p ∈ left') (r : ∀ p, p ∈ right ↔ p ∈ right') :
    binaryPairSignedCoverSum left right = binaryPairSignedCoverSum left' right' := by
  unfold binaryPairSignedCoverSum
  have same {a b : List (Bool × Bool)} (mem : ∀ p, p ∈ a ↔ p ∈ b) :
      (if binaryPairCovers a right then (1 : Int) else 0) = (if binaryPairCovers b right then 1 else 0) := by
    simp only [binaryPairCovers_eq_true, mem]
  rw [signedSubsetSum_eq_of_support (fun chosen => if binaryPairCovers chosen right then 1 else 0) left left' l same]
  apply subsetSum_congr left'
  intro chosen _
  have cover : binaryPairCovers chosen right = true ↔ binaryPairCovers chosen right' = true := by
    simp only [binaryPairCovers_eq_true, r]
  simp only [cover]

private theorem pairCover_matches_conflicts (b : Braid) (base : Bool)
    (left right : List (Fin b.word.length)) (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ left, ∀ j ∈ right, cornerConflictEntry b base i j = binaryPairDot (row i) (column j)) :
    binaryPairCovers (left.map row) (right.map column) = true ↔ CornerLoopCovers b base left right := by
  rw [binaryPairCovers_eq_true]
  constructor
  · intro cover j hj
    obtain ⟨r, hr, dot⟩ := cover (column j) (List.mem_map_of_mem hj)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact ⟨i, hi, of_decide_eq_true ((entries i hi j hj).trans dot)⟩
  · intro cover c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi, edge⟩ := cover j hj
    exact ⟨row i, List.mem_map_of_mem hi, (entries i hi j hj).symm.trans (decide_eq_true edge)⟩

/-- Isolated crossings shift the endpoint. After that shift, a graph of
binary pair types contributes its signed cover sum times the corner sign. -/
theorem shifted_endpoint_eq_binaryPair_cover_sum (b : Braid) (base side : Bool)
    (removed left right : List (Fin b.word.length))
    (partition : (removed ++ (left ++ right)).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ left, ∀ j ∈ right, cornerConflictEntry b base i j = binaryPairDot (row i) (column j)) :
    let shift : Int := (if base then 2 else -2) * removed.length
    reducedChainEulerCoefficient b (cornerQuantum b base - shift) =
      (paritySign (removed.length : Int) * cornerSign b base) * binaryPairSignedCoverSum (left.map row) (right.map column) := by
  let core := left ++ right
  let shift : Int := (if base then 2 else -2) * removed.length
  have loops (j) (hj : j ∈ core) : CornerLoop b base j :=
    (List.mem_append.mp hj).elim (fun h => (leftSide j h).1) (fun h => (rightSide j h).1)
  have nd := (List.sublist_append_right removed core).nodup (partition.nodup_iff.mpr (List.nodup_finRange _))
  have endpoint : sumOverSubsets (fun chosen => cubeEulerTerm b.word (cornerQuantum b base) (switchedCode base chosen)) core =
      cornerSign b base * sumOverSubsets (cornerIndependentWeight b base) core := by
    rw [← subsetSum_mul]
    apply subsetSum_congr_sublist core
    intro chosen sub
    rw [corner_endpoint_term_independent,
      cornerIndependentWeight_perm b base (selectedCrossings_switched_perm base chosen (sub.nodup nd))]
  dsimp only
  rw [euler_eq_subset_sum_after_removing_isolated b base (cornerQuantum b base - shift) removed core partition isolated loops]
  rw [show cornerQuantum b base - shift + (if base then 2 else -2) * removed.length = cornerQuantum b base from
      Int.sub_add_cancel _ shift, endpoint, ← Int.mul_assoc]
  apply congrArg ((paritySign (removed.length : Int) * cornerSign b base) * ·)
  unfold core binaryPairSignedCoverSum signedSubsetSum
  rw [subsetSum_append, subsetSum_map]
  apply subsetSum_congr left
  intro picked subset
  rw [sum_over_other_side b base side picked right
      (fun i hi => mem_cornerLoopSide.mpr (leftSide i (subset hi))) (fun j hj => mem_cornerLoopSide.mpr (rightSide j hj))]
  simp only [List.length_map, pairCover_matches_conflicts b base picked right row column
      (fun i hi j hj => entries i (subset hi) j hj)]
  split <;> simp

private def binaryPairSupportFromFlags (first second third : Bool) : List (Bool × Bool) :=
  (if first then [(true, false)] else []) ++
    (if second then [(false, true)] else []) ++ (if third then [(true, true)] else [])

/-- The occupied nonzero row or column types in a fixed order. -/
def binaryPairNonzeroSupport (xs : List (Bool × Bool)) : List (Bool × Bool) :=
  binaryPairSupportFromFlags (xs.contains (true, false)) (xs.contains (false, true)) (xs.contains (true, true))

/-- Membership in the support records a nonzero type present in the list. -/
theorem mem_binaryPairNonzeroSupport (xs : List (Bool × Bool)) (p : Bool × Bool) :
    p ∈ binaryPairNonzeroSupport xs ↔ p ∈ xs ∧ p ≠ (false, false) := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;>
    simp [binaryPairNonzeroSupport, binaryPairSupportFromFlags, List.mem_append, List.mem_cons,
      List.not_mem_nil] <;> split <;> simp_all

/-- Occupied nonzero types are listed without multiplicity. -/
theorem binaryPairNonzeroSupport_nodup (xs : List (Bool × Bool)) : (binaryPairNonzeroSupport xs).Nodup := by
  unfold binaryPairNonzeroSupport
  cases xs.contains (true, false) <;> cases xs.contains (false, true) <;>
    cases xs.contains (true, true) <;> decide

/-- Two or more nonzero types occupy one of the three pairs or the full triple. -/
theorem binaryPairNonzeroSupport_cases (xs : List (Bool × Bool)) (two : 2 ≤ (binaryPairNonzeroSupport xs).length) :
    let a := xs.count (true,false)
    let b := xs.count (false,true)
    let c := xs.count (true,true)
    (0 < a ∧ 0 < b ∧ c = 0) ∨ (a = 0 ∧ 0 < b ∧ 0 < c) ∨
      (0 < a ∧ b = 0 ∧ 0 < c) ∨ (0 < a ∧ 0 < b ∧ 0 < c) := by
  dsimp only
  simp only [List.count_pos_iff, List.count_eq_zero, ← List.contains_iff_mem]
  unfold binaryPairNonzeroSupport at two
  cases a : xs.contains (true,false) <;> cases b : xs.contains (false,true) <;>
    cases c : xs.contains (true,true) <;>
      simp_all [binaryPairSupportFromFlags]

/-- The endpoint value for normalized rank-two type supports. With two
types on both sides, the orthogonal-matching case consists of two disjoint
edges. The other two-by-two support gives a path and has zero endpoint. -/
def binaryPairEndpointCount (left right : List (Bool × Bool)) : Int :=
  if left.length = 3 ∧ right.length = 3 then 2
  else if left.length = 2 ∧ right.length = 2 ∧ ¬ left.all (fun r => right.contains (r.2, r.1)) then 0
  else 1

private theorem binaryPairCoverSum_table (l₁ l₂ l₃ r₁ r₂ r₃ : Bool)
    (leftSize : 2 ≤ (binaryPairSupportFromFlags l₁ l₂ l₃).length)
    (rightSize : 2 ≤ (binaryPairSupportFromFlags r₁ r₂ r₃).length) :
    binaryPairSignedCoverSum (binaryPairSupportFromFlags l₁ l₂ l₃) (binaryPairSupportFromFlags r₁ r₂ r₃) =
      binaryPairEndpointCount (binaryPairSupportFromFlags l₁ l₂ l₃) (binaryPairSupportFromFlags r₁ r₂ r₃) := by
  cases l₁ <;> cases l₂ <;> cases l₃ <;> cases r₁ <;> cases r₂ <;> cases r₃ <;>
    simp [binaryPairSupportFromFlags] at leftSize rightSize <;> decide

/-- Repeated crossings within a type preserve this coefficient. Only
the occupied types and the presence of the orthogonal matching matter. -/
theorem binaryPairSignedCoverSum_eq_endpoint_count (left right : List (Bool × Bool))
    (leftZeroFree : (false, false) ∉ left) (rightZeroFree : (false, false) ∉ right)
    (leftSize : 2 ≤ (binaryPairNonzeroSupport left).length)
    (rightSize : 2 ≤ (binaryPairNonzeroSupport right).length) :
    binaryPairSignedCoverSum left right =
      binaryPairEndpointCount (binaryPairNonzeroSupport left) (binaryPairNonzeroSupport right) := by
  have support (xs : List (Bool × Bool)) (zeroFree : (false, false) ∉ xs) (p : Bool × Bool) :
      p ∈ xs ↔ p ∈ binaryPairNonzeroSupport xs := by
    rw [mem_binaryPairNonzeroSupport]
    exact ⟨fun h => ⟨h, fun zero => zeroFree (zero ▸ h)⟩, And.left⟩
  rw [binaryPairSignedCoverSum_eq_of_support (support left leftZeroFree) (support right rightZeroFree)]
  exact binaryPairCoverSum_table _ _ _ _ _ _ leftSize rightSize

/-- An all-loop corner whose nonisolated conflict graph contains all
three nonzero binary types on each side has shifted endpoint of magnitude two. -/
theorem not_unit_of_all_six_conflict_types (b : Braid) (base side : Bool)
    (removed left right : List (Fin b.word.length))
    (partition : (removed ++ (left ++ right)).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ left, ∀ j ∈ right, cornerConflictEntry b base i j = binaryPairDot (row i) (column j))
    (leftZeroFree : (false, false) ∉ left.map row) (rightZeroFree : (false, false) ∉ right.map column)
    (leftFull : (binaryPairNonzeroSupport (left.map row)).length = 3)
    (rightFull : (binaryPairNonzeroSupport (right.map column)).length = 3) :
    jonesCoefficient b ≠ oneCoefficient := by
  intro unit
  have count := binaryPairSignedCoverSum_eq_endpoint_count (left.map row) (right.map column)
    leftZeroFree rightZeroFree (by omega) (by omega)
  simp only [binaryPairEndpointCount, leftFull, rightFull, and_self, ite_true] at count
  have coefficient := shifted_endpoint_eq_binaryPair_cover_sum b base side removed left right partition isolated
    leftSide rightSide row column entries
  dsimp only at coefficient
  rw [count, (jonesCoefficient_eq_one_iff b).mp unit] at coefficient
  unfold oneCoefficient cornerSign paritySign at coefficient
  split at coefficient <;> split at coefficient <;> split at coefficient <;> omega

/-- An independent pair supplies two distinct nonzero types. -/
theorem binaryPairSupport_length_of_det {xs : List (Bool × Bool)} {a b : Bool × Bool}
    (ha : a ∈ xs) (hb : b ∈ xs) (det : binaryPairDet a b = true) :
    2 ≤ (binaryPairNonzeroSupport xs).length := by
  have first : a ≠ (false, false) := by
    intro eq
    simp [eq, binaryPairDet] at det
  have second : b ≠ (false, false) := by
    intro eq
    simp [eq, binaryPairDet] at det
  have distinct : a ≠ b := by
    intro eq
    simp [eq, binaryPairDet, Bool.and_comm b.2 b.1] at det
  have nd : ([a, b] : List (Bool × Bool)).Nodup := by simp [distinct]
  have subset : ([a, b] : List (Bool × Bool)) ⊆ binaryPairNonzeroSupport xs := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (mem_binaryPairNonzeroSupport _ _).mpr ⟨ha, first⟩
    · exact (mem_binaryPairNonzeroSupport _ _).mpr ⟨hb, second⟩
  exact nd.length_le_of_subset subset

private theorem binaryPairNonzeroSupport_length_le_three (xs : List (Bool × Bool)) :
    (binaryPairNonzeroSupport xs).length ≤ 3 := by
  unfold binaryPairNonzeroSupport
  generalize xs.contains (true, false) = a
  generalize xs.contains (false, true) = b
  generalize xs.contains (true, true) = c
  cases a <;> cases b <;> cases c <;> decide

private theorem binaryPairNonzeroSupport_filter {α : Type} (xs : List α) (label : α → Bool × Bool) :
    binaryPairNonzeroSupport ((xs.filter fun x => !(label x == (false, false))).map label) =
      binaryPairNonzeroSupport (xs.map label) := by
  have present (p : Bool × Bool) (nonzero : p ≠ (false, false)) :
      (((xs.filter fun x => !(label x == (false, false))).map label).contains p) = (xs.map label).contains p := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, List.contains_iff_mem]
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (List.mem_filter.mp hx).1
    · intro h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, by simpa using nonzero⟩)
  unfold binaryPairNonzeroSupport
  rw [present _ (by decide), present _ (by decide), present _ (by decide)]

/-- A rank-two all-loop corner can be given binary pair types for which
at least two types occur on each side. Its shifted endpoint is given by
the occupied-type table after the isolated crossings are omitted. -/
theorem endpoint_table_of_rank_two_all_loops (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2) :
    ∃ row column : Fin b.word.length → Bool × Bool,
      let left := cornerLoopSide b base side
      let right := cornerLoopSide b base (!side)
      let leftTypes := binaryPairNonzeroSupport (left.map row)
      let rightTypes := binaryPairNonzeroSupport (right.map column)
      let removedCount := (left.map row).count (false, false) + (right.map column).count (false, false)
      let shift : Int := (if base then 2 else -2) * removedCount
      (∀ i ∈ left, ∀ j ∈ right, cornerConflictEntry b base i j = binaryPairDot (row i) (column j)) ∧
      2 ≤ leftTypes.length ∧ 2 ≤ rightTypes.length ∧
      (∃ removed : List (Fin b.word.length), removed.Nodup ∧
        (∀ i ∈ removed, IsolatedCornerLoop b base i) ∧ removed.length = removedCount) ∧
      reducedChainEulerCoefficient b (cornerQuantum b base - shift) =
        (paritySign (removedCount : Int) * cornerSign b base) * binaryPairEndpointCount leftTypes rightTypes := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have all := all_loops_side_partition b base side allLoops
  have nd := all.nodup_iff.mpr (List.nodup_finRange _)
  have leftSide (i) (hi : i ∈ left) := mem_cornerLoopSide.mp hi
  have rightSide (j) (hj : j ∈ right) := mem_cornerLoopSide.mp hj
  obtain ⟨i, hi, j, hj, u, hu, v, hv, pivot, entries⟩ :=
    cornerConflictRank_two_has_binary_pairs b base side left right nd leftSide rightSide rank
  let row := cornerConflictRowPair b base u v
  let column := cornerConflictColumnPair b base i j u v
  change ∀ k ∈ left, ∀ x ∈ right, cornerConflictEntry b base k x = binaryPairDot (row k) (column x) at entries
  have det : (binaryPairDet (row i) (row j) && binaryPairDet (column u) (column v)) = true := by
    rw [← binaryPairDet_dot, ← entries i hi u hu, ← entries i hi v hv, ← entries j hj u hu, ← entries j hj v hv]
    exact pivot
  rw [Bool.and_eq_true] at det
  have leftSize := binaryPairSupport_length_of_det (List.mem_map_of_mem (f := row) hi) (List.mem_map_of_mem hj) det.1
  have rightSize := binaryPairSupport_length_of_det (List.mem_map_of_mem (f := column) hu) (List.mem_map_of_mem hv) det.2
  refine ⟨row, column, entries, leftSize, rightSize, ?_⟩
  let leftZero := left.filter (fun k => row k == (false, false))
  let rightZero := right.filter (fun k => column k == (false, false))
  let leftCore := left.filter (fun k => !(row k == (false, false)))
  let rightCore := right.filter (fun k => !(column k == (false, false)))
  let removed := leftZero ++ rightZero
  have order : (removed ++ (leftCore ++ rightCore)).Perm (List.finRange b.word.length) := by
    have sides : ((leftZero ++ leftCore) ++ (rightZero ++ rightCore)).Perm (left ++ right) :=
      (List.filter_append_perm _ left).append (List.filter_append_perm _ right)
    have commute := ((List.perm_append_comm (l₁ := rightZero) (l₂ := leftCore)).append_right rightCore).append_left leftZero
    have swap : (removed ++ (leftCore ++ rightCore)).Perm ((leftZero ++ leftCore) ++ (rightZero ++ rightCore)) := by
      simpa only [removed, List.append_assoc] using commute
    exact (swap.trans sides).trans all
  have absentLeft (k) (hk : k ∈ left) (zero : row k = (false, false)) (x) : ¬ CornerLoopConflict b base k x := by
    intro edge
    have present : x ∈ left ++ right := all.mem_iff.mpr (List.mem_finRange x)
    rcases List.mem_append.mp present with hl | hr
    · exact cornerLoopConflict_different_tags edge ((leftSide k hk).2.trans (leftSide x hl).2.symm)
    have falseEntry : cornerConflictEntry b base k x = false := by
      rw [entries k hk x hr, zero]
      simp [binaryPairDot]
    rw [show cornerConflictEntry b base k x = true from decide_eq_true edge] at falseEntry
    contradiction
  have absentRight (x) (hx : x ∈ right) (zero : column x = (false, false)) (k) : ¬ CornerLoopConflict b base x k := by
    intro edge
    have present : k ∈ left ++ right := all.mem_iff.mpr (List.mem_finRange k)
    rcases List.mem_append.mp present with hl | hr
    · have falseEntry : cornerConflictEntry b base k x = false := by
        rw [entries k hl x hx, zero]
        simp [binaryPairDot]
      rw [show cornerConflictEntry b base k x = true from
        decide_eq_true ((cornerLoopConflict_symm b base x k).mp edge)] at falseEntry
      contradiction
    · exact cornerLoopConflict_different_tags edge ((rightSide x hx).2.trans (rightSide k hr).2.symm)
  have isolated (x) (hx : x ∈ removed) : IsolatedCornerLoop b base x := by
    refine ⟨allLoops x, fun y ne loop => ?_⟩
    apply Classical.byContradiction
    intro incompatible
    have edge : CornerLoopConflict b base x y := ⟨allLoops x, loop, ne.symm, incompatible⟩
    rcases List.mem_append.mp hx with hl | hr
    · exact absentLeft x (List.mem_filter.mp hl).1 (beq_iff_eq.mp (List.mem_filter.mp hl).2) y edge
    · exact absentRight x (List.mem_filter.mp hr).1 (beq_iff_eq.mp (List.mem_filter.mp hr).2) y edge
  have leftCoreSubset : leftCore ⊆ left := fun _ h => (List.mem_filter.mp h).1
  have rightCoreSubset : rightCore ⊆ right := fun _ h => (List.mem_filter.mp h).1
  have noZero {xs : List (Fin b.word.length)} (label : Fin b.word.length → Bool × Bool) :
      (false, false) ∉ (xs.filter fun x => !(label x == (false, false))).map label := by
    intro h
    obtain ⟨x, hx, zero⟩ := List.mem_map.mp h
    have labelNZ := (List.mem_filter.mp hx).2
    simp [zero] at labelNZ
  have lc := binaryPairNonzeroSupport_filter left row
  have rc := binaryPairNonzeroSupport_filter right column
  have count := binaryPairSignedCoverSum_eq_endpoint_count (leftCore.map row) (rightCore.map column)
    (noZero row) (noZero column) (by rwa [lc]) (by rwa [rc])
  have endpoint := shifted_endpoint_eq_binaryPair_cover_sum b base side removed leftCore rightCore order isolated
    (fun k h => leftSide k (leftCoreSubset h)) (fun k h => rightSide k (rightCoreSubset h)) row column
    (fun k hk x hx => entries k (leftCoreSubset hk) x (rightCoreSubset hx))
  dsimp only at endpoint ⊢
  have removedCount : removed.length = (left.map row).count (false, false) + (right.map column).count (false, false) := by
    simp only [removed, List.length_append, List.count_eq_length_filter, List.filter_map, List.length_map,
      leftZero, rightZero, Function.comp_def]
  have removedND := (List.sublist_append_left removed (leftCore ++ rightCore)).nodup
    (order.nodup_iff.mpr (List.nodup_finRange _))
  refine ⟨⟨removed, removedND, isolated, removedCount⟩, ?_⟩
  rwa [count, lc, rc, removedCount] at endpoint

/-- Among the rank-two all-loop corners of a unit-Jones braid, at least
one side uses exactly two nonzero types. -/
theorem two_conflict_types_on_one_side_of_unit (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ row column : Fin b.word.length → Bool × Bool,
      let left := cornerLoopSide b base side
      let right := cornerLoopSide b base (!side)
      (∀ i ∈ left, ∀ j ∈ right, cornerConflictEntry b base i j = binaryPairDot (row i) (column j)) ∧
      ((binaryPairNonzeroSupport (left.map row)).length = 2 ∨ (binaryPairNonzeroSupport (right.map column)).length = 2) := by
  obtain ⟨row, column, entries, leftSize, rightSize, _, endpoint⟩ := endpoint_table_of_rank_two_all_loops b base side allLoops rank
  refine ⟨row, column, entries, ?_⟩
  have leftBound := binaryPairNonzeroSupport_length_le_three ((cornerLoopSide b base side).map row)
  have rightBound := binaryPairNonzeroSupport_length_le_three ((cornerLoopSide b base (!side)).map column)
  apply Classical.byContradiction
  intro neither
  have left3 : (binaryPairNonzeroSupport ((cornerLoopSide b base side).map row)).length = 3 := by omega
  have right3 : (binaryPairNonzeroSupport ((cornerLoopSide b base (!side)).map column)).length = 3 := by omega
  simp only [binaryPairEndpointCount, left3, right3, and_self, ite_true] at endpoint
  rw [(jonesCoefficient_eq_one_iff b).mp unit] at endpoint
  unfold oneCoefficient cornerSign paritySign at endpoint
  split at endpoint <;> split at endpoint <;> split at endpoint <;> omega

/-- When the shifted endpoint survives for a unit-Jones knot, the number
of nonisolated crossings is a multiple of three. A core of at most six
crossings gives crossing excess at most six, while a core of at most nine
gives crossing excess at most eight. -/
theorem excess_bounds_of_unit_rank_two_with_nonzero_endpoint (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ row column : Fin b.word.length → Bool × Bool,
      let left := (cornerLoopSide b base side).map row
      let right := (cornerLoopSide b base (!side)).map column
      let removedCount := left.count (false, false) + right.count (false, false)
      binaryPairEndpointCount (binaryPairNonzeroSupport left) (binaryPairNonzeroSupport right) ≠ 0 →
      3 ∣ b.word.length - removedCount ∧
      (b.word.length ≤ removedCount + 6 → b.word.length ≤ b.gaps + 6) ∧
      (b.word.length ≤ removedCount + 9 → b.word.length ≤ b.gaps + 8) := by
  obtain ⟨row, column, _, _, _, ⟨removed, nd, isolated, count⟩, endpoint⟩ :=
    endpoint_table_of_rank_two_all_loops b base side allLoops rank
  refine ⟨row, column, ?_⟩
  dsimp only
  rw [← count] at endpoint ⊢
  intro nonzero
  let shift : Int := (if base then 2 else -2) * removed.length
  have degree : cornerQuantum b base = shift := by
    apply Classical.byContradiction
    intro different
    have qNZ : cornerQuantum b base - shift ≠ 0 := by omega
    rw [(jonesCoefficient_eq_one_iff b).mp unit, oneCoefficient, ite_eq_right qNZ] at endpoint
    have signNZ (i : Int) : paritySign i ≠ 0 := by unfold paritySign; split <;> decide
    exact (Int.mul_ne_zero (Int.mul_ne_zero (signNZ _) (signNZ _)) nonzero) endpoint.symm
  have oneCircle := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have capDegree := cornerQuantum_of_one_circle b base oneCircle
  have capBalance : 3 * (cornerCapCrossings b base).length = b.word.length + 2 * removed.length := by
    rw [degree] at capDegree
    cases base <;> simp only [shift, Bool.false_eq_true, ite_false, ite_true] at capDegree <;> omega
  have caps : removed ⊆ cornerCapCrossings b base :=
    fun i hi => isolated_corner_mem_caps b base allLoops (isolated i hi)
  have isoBound := nd.length_le_of_subset caps
  have atMostOneMerge (size : b.word.length ≤ removed.length + 9) :
      (cornerCapCrossings b base).length ≤ b.gaps + 2 :=
    cornerCaps_le_gaps_add_two_of_few_nonisolated_caps b base oneCircle allLoops removed nd isolated (by omega)
  refine ⟨⟨(cornerCapCrossings b base).length - removed.length, by omega⟩, ?_, ?_⟩
  · intro length
    have bound := atMostOneMerge (by omega)
    omega
  · intro length
    have bound := atMostOneMerge length
    omega

end Jones.Khovanov.Adequacy
