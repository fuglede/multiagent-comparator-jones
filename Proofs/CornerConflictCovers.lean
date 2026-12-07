import Proofs.CornerIsolatedLoop

/-! Sum the extremal coefficient over neighborhood covers of one loop side. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube
open scoped Classical

/-- Sum over all lists obtained by independently keeping or dropping each
entry of `vertices`, in their original order. -/
def sumOverSubsets (f : List α → Int) : List α → Int
  | [] => f []
  | v :: tail => sumOverSubsets f tail + sumOverSubsets (fun chosen => f (v :: chosen)) tail

theorem subsetSum_congr {f g : List α → Int} (xs : List α)
    (agree : ∀ picked : List α, picked ⊆ xs → f picked = g picked) :
    sumOverSubsets f xs = sumOverSubsets g xs := by
  induction xs generalizing f g with
  | nil => exact agree [] (fun _ h => h)
  | cons x xs ih =>
    simp only [sumOverSubsets]
    rw [ih (fun l h => agree l (fun a ha => List.mem_cons_of_mem _ (h ha))),
      ih (fun l h => agree (x :: l) (fun a ha => by
        simp only [List.mem_cons] at ha ⊢
        exact ha.imp id (fun ha => h ha)))]

theorem subsetSum_congr_sublist (xs : List α) {f g : List α → Int}
    (agree : ∀ picked, picked.Sublist xs → f picked = g picked) :
    sumOverSubsets f xs = sumOverSubsets g xs := by
  induction xs generalizing f g with
  | nil => exact agree [] .slnil
  | cons x xs ih =>
    simp only [sumOverSubsets]
    rw [ih (fun picked sub => agree picked (sub.cons x))]
    rw [ih (fun picked sub => agree (x :: picked) (sub.cons_cons x))]

theorem subsetSum_add (xs : List α) (f g : List α → Int) :
    sumOverSubsets (fun l => f l + g l) xs = sumOverSubsets f xs + sumOverSubsets g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOverSubsets, ih]
    omega

theorem subsetSum_mul (xs : List α) (c : Int) (f : List α → Int) :
    sumOverSubsets (fun l => c * f l) xs = c * sumOverSubsets f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOverSubsets, ih, Int.mul_add]

@[simp] theorem subsetSum_zero (xs : List α) : sumOverSubsets (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOverSubsets, ih]

theorem subsetSum_append (left right : List α) (f : List α → Int) :
    sumOverSubsets f (left ++ right) =
      sumOverSubsets (fun l => sumOverSubsets (fun r => f (l ++ r)) right) left := by
  induction left generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, sumOverSubsets, ih]

theorem subsetSum_perm {left right : List α} (perm : left.Perm right)
    (f : List α → Int) (invariant : ∀ {xs ys}, xs.Perm ys → f xs = f ys) :
    sumOverSubsets f left = sumOverSubsets f right := by
  induction perm generalizing f with
  | nil => rfl
  | cons x _ ih =>
    rw [sumOverSubsets, sumOverSubsets, ih f invariant,
      ih (fun l => f (x :: l)) (fun p => invariant (p.cons x))]
  | swap x y rest =>
    simp only [sumOverSubsets]
    have same := subsetSum_congr rest (fun picked _ => invariant (List.Perm.swap x y picked))
    rw [same]
    omega
  | trans _ _ leftIH rightIH => exact (leftIH f invariant).trans (rightIH f invariant)

/-- It suffices to check permutation invariance on duplicate-free
selections from the source list. -/
theorem subsetSum_perm_of_nodup {left right : List α} (perm : left.Perm right)
    (nd : left.Nodup) (f : List α → Int)
    (invariant : ∀ {xs ys}, xs.Perm ys → xs.Nodup → xs ⊆ left → f xs = f ys) :
    sumOverSubsets f left = sumOverSubsets f right := by
  induction perm generalizing f with
  | nil => rfl
  | cons x _ ih =>
    rw [sumOverSubsets, sumOverSubsets]
    have along := List.nodup_cons.mp nd
    rw [ih along.2 f (fun p chosen inside => invariant p chosen (fun a ha => List.mem_cons_of_mem _ (inside ha)))]
    rw [ih along.2 (fun l => f (x :: l)) (fun p chosen inside =>
      invariant (p.cons x) (List.nodup_cons.mpr ⟨fun h => along.1 (inside h),chosen⟩)
        (fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (inside h))))]
  | swap x y rest =>
    simp only [sumOverSubsets]
    have same := subsetSum_congr_sublist rest (fun picked sub =>
      invariant (List.Perm.swap x y picked) (((sub.cons_cons x).cons_cons y).nodup nd)
        ((sub.cons_cons x).cons_cons y).subset)
    rw [same]
    omega
  | trans p q leftIH rightIH =>
    exact (leftIH nd f invariant).trans (rightIH (p.nodup_iff.mp nd) f
      (fun r chosen inside => invariant r chosen (fun a ha => p.mem_iff.mpr (inside ha))))

def subsetGuard (p : α → Bool) (f : List α → Int) (l : List α) : Int :=
  if ∀ x ∈ l, p x = true then f l else 0

theorem subsetSum_filter (p : α → Bool) (xs : List α) (f : List α → Int) :
    sumOverSubsets (subsetGuard p f) xs =
      sumOverSubsets f (xs.filter p) := by
  induction xs generalizing f with
  | nil => simp [sumOverSubsets, subsetGuard]
  | cons x xs ih =>
    by_cases keep : p x = true
    · simp only [List.filter_cons, keep, ite_true, sumOverSubsets, ih]
      rw [← ih (fun l => f (x :: l))]
      exact congrArg (_ + ·) (subsetSum_congr xs (fun picked _ => by simp [subsetGuard, keep]))
    · simp only [List.filter_cons, keep, Bool.false_eq_true, ite_false, sumOverSubsets, ih]
      rw [show sumOverSubsets (fun l => subsetGuard p f (x :: l)) xs = 0 by
        rw [← subsetSum_zero xs]
        exact subsetSum_congr xs (fun picked _ => by simp [subsetGuard, keep]), Int.add_zero]

theorem subsetSum_parity (xs : List α) :
    sumOverSubsets (fun l => paritySign (l.length : Int)) xs = if xs = [] then 1 else 0 := by
  cases xs with
  | nil => simp [sumOverSubsets, paritySign]
  | cons x xs =>
    simp only [sumOverSubsets, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int,
      paritySign_add_one, List.cons_ne_nil, ite_false]
    have neg := subsetSum_mul xs (-1) (fun l => paritySign (l.length : Int))
    simp only [Int.neg_mul, Int.one_mul] at neg
    rw [neg, Int.add_right_neg]

private theorem sum_map_pair (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem choices_subsetSum (base : Bool) (xs : List α) (f : List α → Int) :
    ((choices xs.length).map (fun bits => f (chosenEntries base xs bits))).sum = sumOverSubsets f xs := by
  induction xs generalizing f with
  | nil => simp [choices, chosenEntries, sumOverSubsets]
  | cons x xs ih =>
    rw [List.length_cons, choices_pair_sum _ base, sum_map_pair, sumOverSubsets]
    cases base <;> simp only [chosenEntries, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false, ih] <;>
      exact congrArg (sumOverSubsets f xs + ·) (ih (fun l => f (x :: l)))

theorem chosen_finRange {m : Nat} (base : Bool) (c : {bits // bits ∈ choices m}) :
    chosenEntries base (List.finRange m) c.val = selectedCrossings base (codeOfChoice c) := by
  have coded : (List.finRange m).map (codeOfChoice c) = c.val := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  rw [← coded]
  simpa [selectedCrossings] using chosenEntries_map base (List.finRange m) id (codeOfChoice c)

theorem cornerIndependentSum_eq_subsets (b : Braid) (base : Bool) :
    cornerIndependentSum b base =
      sumOverSubsets (cornerIndependentWeight b base) (List.finRange b.word.length) := by
  unfold cornerIndependentSum
  rw [List.map_congr_left (fun c _ => congrArg (cornerIndependentWeight b base) (chosen_finRange base c).symm),
    List.attach_map_val (f := fun bits => cornerIndependentWeight b base
      (chosenEntries base (List.finRange b.word.length) bits)),
    ← choices_subsetSum base, List.length_finRange]

theorem euler_eq_corner_subset_sum (b : Braid) (base : Bool) (q : Int) :
    reducedChainEulerCoefficient b q =
      sumOverSubsets (fun chosen => cubeEulerTerm b.word q (switchedCode base chosen)) (List.finRange b.word.length) := by
  let all := List.finRange b.word.length
  let term (chosen : List (Fin b.word.length)) := cubeEulerTerm b.word q (switchedCode base chosen)
  have choicesSum := choices_subsetSum base all term
  rw [show all.length = b.word.length from List.length_finRange] at choicesSum
  have each (c : {bits // bits ∈ choices b.word.length}) :
      cubeEulerTerm b.word q (codeOfChoice c) = term (chosenEntries base all c.val) := by
    unfold term
    rw [chosen_finRange, switchedCode_selectedCrossings]
  rw [reducedEuler_sum_codes, List.map_congr_left (fun c _ => each c),
    List.attach_map_val (f := fun bits => term (chosenEntries base all bits)), choicesSum]

/-- All corner loops of a given side tag. -/
noncomputable def cornerLoopSide (b : Braid) (base side : Bool) : List (Fin b.word.length) :=
  ((List.finRange b.word.length).filter (fun i => decide (CornerLoop b base i))).filter
    (fun i => crossingTag b base i == side)

@[simp] theorem mem_cornerLoopSide {b : Braid} {base side : Bool} {i : Fin b.word.length} :
    i ∈ cornerLoopSide b base side ↔ CornerLoop b base i ∧ crossingTag b base i = side := by
  simp [cornerLoopSide, and_comm]

/-- The selected loops conflict with every member of `other`. -/
def CornerLoopCovers (b : Braid) (base : Bool) (picked other : List (Fin b.word.length)) : Prop :=
  ∀ j ∈ other, ∃ i ∈ picked, CornerLoopConflict b base i j

private theorem weight_filter_loops (b : Braid) (base : Bool) :
    sumOverSubsets (cornerIndependentWeight b base) (List.finRange b.word.length) =
      sumOverSubsets (cornerIndependentWeight b base)
        ((List.finRange b.word.length).filter (fun i => decide (CornerLoop b base i))) := by
  rw [← subsetSum_filter]
  apply subsetSum_congr
  intro picked _
  unfold subsetGuard
  by_cases loops : ∀ i ∈ picked, CornerLoop b base i
  · have keep : ∀ i ∈ picked, decide (CornerLoop b base i) = true := fun i hi => decide_eq_true (loops i hi)
    rw [ite_eq_left keep]
  · have no : ¬ CornerIndependent b base picked := fun h => loops h.1
    have drop : ¬ ∀ i ∈ picked, decide (CornerLoop b base i) = true :=
      fun h => loops (fun i hi => of_decide_eq_true (h i hi))
    rw [ite_eq_right drop, cornerIndependentWeight, ite_eq_right no]

theorem sides_perm (b : Braid) (base side : Bool) :
    (cornerLoopSide b base side ++ cornerLoopSide b base (!side)).Perm
      ((List.finRange b.word.length).filter (fun i => decide (CornerLoop b base i))) := by
  have opposite (i : Fin b.word.length) : (crossingTag b base i == !side) = !(crossingTag b base i == side) := by
    cases crossingTag b base i <;> cases side <;> rfl
  simpa only [cornerLoopSide, opposite] using
    List.filter_append_perm (fun i => crossingTag b base i == side)
      ((List.finRange b.word.length).filter (fun i => decide (CornerLoop b base i)))

private theorem independent_append_iff {b : Braid} {base side : Bool} {left right : List (Fin b.word.length)}
    (leftSide : left ⊆ cornerLoopSide b base side) (rightSide : right ⊆ cornerLoopSide b base (!side)) :
    CornerIndependent b base (left ++ right) ↔ ∀ j ∈ right, ¬ ∃ i ∈ left, CornerLoopConflict b base i j := by
  constructor
  · intro independent j hj
    rintro ⟨i,hi,_,_,ne,bad⟩
    exact bad (independent.2 i (List.mem_append_left _ hi) j (List.mem_append_right _ hj) ne)
  · intro cross
    have onLeft {i} (hi : i ∈ left) := mem_cornerLoopSide.mp (leftSide hi)
    have onRight {i} (hi : i ∈ right) := mem_cornerLoopSide.mp (rightSide hi)
    have loop {i} (hi : i ∈ left ++ right) : CornerLoop b base i :=
      (List.mem_append.mp hi).elim (fun h => (onLeft h).1) (fun h => (onRight h).1)
    refine ⟨fun _ => loop, ?_⟩
    intro i hi j hj ne
    apply Classical.byContradiction
    intro incompatible
    have edge : CornerLoopConflict b base i j := ⟨loop hi, loop hj, ne, incompatible⟩
    rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hj with hj | hj
    · exact cornerLoopConflict_different_tags edge ((onLeft hi).2.trans (onLeft hj).2.symm)
    · exact cross j hj ⟨i,hi,edge⟩
    · exact cross i hi ⟨j,hj,(cornerLoopConflict_symm b base i j).mp edge⟩
    · exact cornerLoopConflict_different_tags edge ((onRight hi).2.trans (onRight hj).2.symm)

theorem sum_over_other_side (b : Braid) (base side : Bool) (left right : List (Fin b.word.length))
    (leftSide : left ⊆ cornerLoopSide b base side) (rightSide : right ⊆ cornerLoopSide b base (!side)) :
    sumOverSubsets (fun r => cornerIndependentWeight b base (left ++ r)) right =
      if CornerLoopCovers b base left right then paritySign (left.length : Int) else 0 := by
  let available (j : Fin b.word.length) : Bool := decide (¬ ∃ i ∈ left, CornerLoopConflict b base i j)
  let sign := paritySign (left.length : Int)
  have empty_iff : right.filter available = [] ↔ CornerLoopCovers b base left right := by
    rw [List.filter_eq_nil_iff]
    simp [available, CornerLoopCovers]
  calc
    sumOverSubsets (fun r => cornerIndependentWeight b base (left ++ r)) right =
        sumOverSubsets (fun r => sign * subsetGuard available (fun l => paritySign (l.length : Int)) r) right := by
      apply subsetSum_congr
      intro picked inRight
      simp only [cornerIndependentWeight, independent_append_iff leftSide (fun _ h => rightSide (inRight h)),
        subsetGuard, available,
        decide_eq_true_eq, List.length_append, Int.natCast_add, paritySign_add, sign]
      split <;> simp_all
    _ = sign * sumOverSubsets (fun r => paritySign (r.length : Int)) (right.filter available) := by
      rw [subsetSum_mul]
      exact congrArg (sign * ·) (subsetSum_filter available right (fun l => paritySign (l.length : Int)))
    _ = _ := by
      rw [subsetSum_parity]
      change sign * (if right.filter available = [] then 1 else 0) =
        if CornerLoopCovers b base left right then sign else 0
      by_cases cover : CornerLoopCovers b base left right
      · rw [ite_eq_left cover, ite_eq_left (empty_iff.mpr cover), Int.mul_one]
      · rw [ite_eq_right cover, ite_eq_right (fun h => cover (empty_iff.mp h)), Int.mul_zero]

/-- At the raw endpoint, only selections on one side whose conflicts
cover every loop on the other side survive the alternating sum. -/
theorem corner_endpoint_coeff_eq_signed_covers (b : Braid) (base side : Bool) :
    reducedChainEulerCoefficient b (cornerQuantum b base) = cornerSign b base *
      sumOverSubsets (fun picked => if CornerLoopCovers b base picked (cornerLoopSide b base (!side)) then
        paritySign (picked.length : Int) else 0) (cornerLoopSide b base side) := by
  rw [corner_endpoint_coeff_eq_independent_sum, cornerIndependentSum_eq_subsets, weight_filter_loops,
    ← subsetSum_perm (sides_perm b base side) _ (cornerIndependentWeight_perm b base), subsetSum_append]
  congr 1
  exact subsetSum_congr _ (fun left h => sum_over_other_side b base side left _ h (fun _ h => h))

/-- When a loop side is empty its only cover is the empty selection,
and that selection covers precisely an empty opposite side. -/
theorem corner_endpoint_coeff_of_empty_loop_side (b : Braid) (base side : Bool)
    (empty : cornerLoopSide b base side = []) :
    reducedChainEulerCoefficient b (cornerQuantum b base) =
      if cornerLoopSide b base (!side) = [] then cornerSign b base else 0 := by
  rw [corner_endpoint_coeff_eq_signed_covers b base side, empty, sumOverSubsets]
  by_cases other : cornerLoopSide b base (!side) = []
  · simp [other, CornerLoopCovers, paritySign]
  · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ other
    have no : ¬ CornerLoopCovers b base [] (cornerLoopSide b base (!side)) := by
      intro cover
      obtain ⟨i,hi,_⟩ := cover j hj
      exact List.not_mem_nil hi
    simp [other, no]

theorem subsetSum_nonempty_parity {xs : List α} (nonempty : xs ≠ []) :
    sumOverSubsets (fun l => if l = [] then 0 else paritySign (l.length : Int)) xs = -1 := by
  have one (ys : List α) : sumOverSubsets (fun l => if l = [] then 1 else 0) ys = 1 := by
    induction ys with
    | nil => simp [sumOverSubsets]
    | cons x ys ih => simp [sumOverSubsets, ih]
  have split : sumOverSubsets (fun l => if l = [] then 0 else paritySign (l.length : Int)) xs + 1 =
      sumOverSubsets (fun l => paritySign (l.length : Int)) xs := by
    rw [← one xs, ← subsetSum_add]
    apply subsetSum_congr
    intro l _
    by_cases empty : l = [] <;> simp [empty, paritySign]
  rw [subsetSum_parity, ite_eq_right nonempty] at split
  omega

/-- A nonempty complete bipartite loop conflict graph gives the
negative of the corner sign at the raw endpoint. -/
theorem corner_endpoint_coeff_of_complete_conflict (b : Braid) (base side : Bool)
    (left : cornerLoopSide b base side ≠ []) (right : cornerLoopSide b base (!side) ≠ [])
    (complete : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      CornerLoopConflict b base i j) :
    reducedChainEulerCoefficient b (cornerQuantum b base) = -cornerSign b base := by
  rw [corner_endpoint_coeff_eq_signed_covers b base side]
  have sum : sumOverSubsets (fun picked => if CornerLoopCovers b base picked (cornerLoopSide b base (!side)) then
        paritySign (picked.length : Int) else 0) (cornerLoopSide b base side) = -1 := by
    calc
      _ = sumOverSubsets (fun l => if l = [] then 0 else paritySign (l.length : Int))
          (cornerLoopSide b base side) := by
        apply subsetSum_congr
        intro picked subset
        cases picked with
        | nil =>
          obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ right
          have no : ¬ CornerLoopCovers b base [] (cornerLoopSide b base (!side)) := by
            intro cover
            obtain ⟨i,hi,_⟩ := cover j hj
            exact List.not_mem_nil hi
          simp [no]
        | cons i rest =>
          have cover : CornerLoopCovers b base (i :: rest) (cornerLoopSide b base (!side)) :=
            fun j hj => ⟨i, List.mem_cons_self, complete i (subset List.mem_cons_self) j hj⟩
          simp [cover]
      _ = -1 := subsetSum_nonempty_parity left
  rw [sum, Int.mul_neg, Int.mul_one]

private theorem other_side_mem_of_conflict {b : Braid} {base side : Bool} {i j : Fin b.word.length}
    (edge : CornerLoopConflict b base i j) (tag : crossingTag b base i = side) :
    j ∈ cornerLoopSide b base (!side) := by
  refine mem_cornerLoopSide.mpr ⟨edge.2.1, ?_⟩
  have diff := cornerLoopConflict_different_tags edge
  rw [tag] at diff
  cases h : crossingTag b base j <;> cases side <;> simp_all

private theorem full_side_covers_of_unit_at_zero_endpoint (b : Braid) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (degree : cornerQuantum b base = 0) :
    CornerLoopCovers b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) := by
  intro j hj
  obtain ⟨loop,tag⟩ := mem_cornerLoopSide.mp hj
  obtain ⟨i,edge,_⟩ := every_loop_conflicts_of_unit_at_zero_endpoint b base unit degree j loop
  refine ⟨i, ?_, (cornerLoopConflict_symm b base j i).mp edge⟩
  simpa using other_side_mem_of_conflict edge tag

/-- When one loop side is a singleton at a zero raw endpoint of a
unit-Jones braid, its loop meets every opposite-side loop in the conflict
graph, the other side is nonempty, and the corner sign is negative. -/
theorem singleton_loop_side_of_unit_at_zero_endpoint (b : Braid) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (degree : cornerQuantum b base = 0)
    (i : Fin b.word.length) (single : cornerLoopSide b base side = [i]) :
    (∀ j ∈ cornerLoopSide b base (!side), CornerLoopConflict b base i j) ∧
      cornerLoopSide b base (!side) ≠ [] ∧ cornerSign b base = -1 := by
  have belongs : i ∈ cornerLoopSide b base side := by simp [single]
  obtain ⟨loop,tag⟩ := mem_cornerLoopSide.mp belongs
  obtain ⟨j,edge,_⟩ := every_loop_conflicts_of_unit_at_zero_endpoint b base unit degree i loop
  have nonempty : cornerLoopSide b base (!side) ≠ [] := List.ne_nil_of_mem (other_side_mem_of_conflict edge tag)
  have universal (j : Fin b.word.length) (hj : j ∈ cornerLoopSide b base (!side)) : CornerLoopConflict b base i j := by
    obtain ⟨jl,jt⟩ := mem_cornerLoopSide.mp hj
    obtain ⟨k,edge,_⟩ := every_loop_conflicts_of_unit_at_zero_endpoint b base unit degree j jl
    have onSide : k ∈ cornerLoopSide b base side := by simpa using other_side_mem_of_conflict (side := !side) edge jt
    have eq : k = i := by simpa [single] using onSide
    exact (cornerLoopConflict_symm b base j i).mp (eq ▸ edge)
  have calcSign := corner_endpoint_coeff_of_complete_conflict b base side (List.ne_nil_of_mem belongs) nonempty
    (fun k hk j hj => by
      have eq : k = i := by simpa [single] using hk
      subst k
      exact universal j hj)
  rw [(jonesCoefficient_eq_one_iff b).mp unit, degree] at calcSign
  simp [oneCoefficient] at calcSign
  exact ⟨universal, nonempty, by omega⟩

/-- At a zero raw endpoint of a unit-Jones braid with two loops on one
side, both or neither of those loops must cover the opposite side.
The corner sign distinguishes the two cases. -/
theorem pair_loop_side_of_unit_at_zero_endpoint (b : Braid) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (degree : cornerQuantum b base = 0)
    (i k : Fin b.word.length) (pair : cornerLoopSide b base side = [i,k]) :
    let other := cornerLoopSide b base (!side)
    (cornerSign b base = 1 ∧ ¬ CornerLoopCovers b base [i] other ∧ ¬ CornerLoopCovers b base [k] other) ∨
    (cornerSign b base = -1 ∧ CornerLoopCovers b base [i] other ∧ CornerLoopCovers b base [k] other) := by
  let other := cornerLoopSide b base (!side)
  have belongs : i ∈ cornerLoopSide b base side := by simp [pair]
  obtain ⟨loop,tag⟩ := mem_cornerLoopSide.mp belongs
  obtain ⟨j,edge,_⟩ := every_loop_conflicts_of_unit_at_zero_endpoint b base unit degree i loop
  have jOther : j ∈ other := other_side_mem_of_conflict edge tag
  have noEmpty : ¬ CornerLoopCovers b base [] other := by
    intro cover
    obtain ⟨v,hv,_⟩ := cover j jOther
    exact List.not_mem_nil hv
  have both : CornerLoopCovers b base [i,k] other := by
    rw [← pair]
    exact full_side_covers_of_unit_at_zero_endpoint b base side unit degree
  have endpoint := corner_endpoint_coeff_eq_signed_covers b base side
  rw [(jonesCoefficient_eq_one_iff b).mp unit, degree, pair] at endpoint
  change 1 = cornerSign b base * sumOverSubsets (fun picked => if CornerLoopCovers b base picked other then
    paritySign (picked.length : Int) else 0) [i,k] at endpoint
  change (cornerSign b base = 1 ∧ ¬ CornerLoopCovers b base [i] other ∧ ¬ CornerLoopCovers b base [k] other) ∨
    (cornerSign b base = -1 ∧ CornerLoopCovers b base [i] other ∧ CornerLoopCovers b base [k] other)
  by_cases coversI : CornerLoopCovers b base [i] other <;>
    by_cases coversK : CornerLoopCovers b base [k] other <;>
    simp [sumOverSubsets, paritySign, noEmpty, both, coversI, coversK] at endpoint ⊢ <;> omega

end Jones.Khovanov.Adequacy
