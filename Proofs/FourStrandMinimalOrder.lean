import Proofs.FourStrandNineCover
import Proofs.BraidReductionReplay
import Proofs.GeneratorRepetition

/-!
# Minimal cyclic order for four-strand braids

Choose a Markov-equivalent, block-ordered representative of least unsigned
code at a fixed width and length. A checked replay to a lower order rules
out the signing of such a representative.
-/

namespace Jones.FourStrandMinimalOrder

open FourStrandBlockOrder FourStrandNine BraidReduction CoxeterBraid

/-- Code the unsigned word in base three. -/
def code (w : Indices) : Nat := w.foldl (fun acc i => 3*acc + i.val) 0

def rotate (w : List α) (cut : Nat) : List α := w.drop cut ++ w.take cut

theorem rotate_markov (w : Word) (cut : Nat) : MarkovEquivalent ⟨3,w⟩ ⟨3,rotate w cut⟩ := by
  have move := MarkovStep.cycle (w.take cut) (w.drop cut)
  rw [List.take_append_drop] at move
  exact .step move

private theorem rotate_length (w : List α) (cut : Nat) : (rotate w cut).length = w.length := by
  rw [rotate, List.length_append, List.length_drop, List.length_take]
  omega

private theorem rotate_map (f : α → β) (w : List α) (cut : Nat) :
    (rotate w cut).map f = rotate (w.map f) cut := by
  simp [rotate, List.map_append, List.map_drop, List.map_take]

private theorem ordered_tail (i : Fin 3) (w : Indices) (h : ordered (i :: w) = true) :
    ordered w = true := by
  cases w with
  | nil => rfl
  | cons j w => exact (Bool.and_eq_true_iff.mp h).2

private theorem ordered_take (w : Indices) (k : Nat) (h : ordered w = true) :
    ordered (w.take k) = true := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons i w =>
      cases w with
      | nil => simp [ordered]
      | cons j w =>
        cases k with
        | zero => rfl
        | succ k =>
          have tail := ih (j :: w) (ordered_tail i (j :: w) h)
          have pair := (Bool.and_eq_true_iff.mp h).1
          simpa only [List.take_succ_cons, ordered, pair, Bool.true_and] using tail

private theorem ordered_drop (w : Indices) (k : Nat) (h : ordered w = true) :
    ordered (w.drop k) = true := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons i w => exact ih w (ordered_tail i w h)

private theorem ordered_append_at_middle (u v : Indices) (hu : ordered u = true)
    (hv : ordered v = true) (middle : v.head? = some 1) : ordered (u ++ v) = true := by
  induction u with
  | nil => exact hv
  | cons i u ih =>
    have tail := ih (ordered_tail i u hu)
    cases u with
    | nil =>
      cases v with
      | nil => simp at middle
      | cons j v =>
        have index : j = 1 := Option.some.inj middle
        subst j
        simp [ordered, hv]
    | cons j u =>
      have pair := (Bool.and_eq_true_iff.mp hu).1
      simpa only [List.cons_append, ordered, pair, Bool.true_and] using tail

private theorem ordered_rotate (w : Indices) (cut : Nat) (hw : ordered w = true)
    (middle : w.head? = some 1) : ordered (rotate w cut) = true := by
  cases cut with
  | zero => simpa [rotate] using hw
  | succ k =>
    apply ordered_append_at_middle _ _ (ordered_drop w _ hw) (ordered_take w _ hw)
    cases w with
    | nil => simp at middle
    | cons i w => exact middle

/-- The order is block-ordered and the cut is at a middle crossing. -/
def Normal (w : Word) : Prop :=
  ordered (w.map Crossing.index) = true ∧ (w.map Crossing.index).head? = some 1

/-- A fixed-length Markov-equivalent normal word cannot have a lower unsigned code. -/
def IsMinimal (w : Word) : Prop :=
  ∀ v : Word, MarkovEquivalent ⟨3,w⟩ ⟨3,v⟩ → v.length = w.length → Normal v →
    code (w.map Crossing.index) ≤ code (v.map Crossing.index)

theorem minimize (w : Word) (normal : Normal w) :
    ∃ v : Word, MarkovEquivalent ⟨3,w⟩ ⟨3,v⟩ ∧ v.length = w.length ∧ Normal v ∧ IsMinimal v := by
  classical
  by_cases lower : ∃ v : Word, MarkovEquivalent ⟨3,w⟩ ⟨3,v⟩ ∧ v.length = w.length ∧ Normal v ∧
      code (v.map Crossing.index) < code (w.map Crossing.index)
  · obtain ⟨v,move,len,normalV,less⟩ := lower
    obtain ⟨z,further,same,normalZ,least⟩ := minimize v normalV
    exact ⟨z,move.trans further,same.trans len,normalZ,least⟩
  · refine ⟨w,.refl _,rfl,normal,?_⟩
    intro v move len normalV
    exact Nat.le_of_not_gt (fun less => lower ⟨v,move,len,normalV,less⟩)
termination_by code (w.map Crossing.index)

theorem normal_representative (w : Word) (knot : IsKnot ⟨3,w⟩) :
    ∃ v : Word, MarkovEquivalent ⟨3,w⟩ ⟨3,v⟩ ∧ v.length = w.length ∧ Normal v ∧ IsMinimal v := by
  obtain ⟨_,_,counts⟩ := GeneratorRepetition.extra_indices ⟨3,w⟩ knot
  have present : (1 : Fin 3) ∈ w.map Crossing.index := List.count_pos_iff.mp (by
    have := counts 1
    change (w.map Crossing.index).count 1 = 1 + _ at this
    omega)
  obtain ⟨c,member,isMiddle⟩ := List.mem_map.mp present
  obtain ⟨front,tail,rfl⟩ := List.append_of_mem member
  let rotated := c :: (tail ++ front)
  let sorted := normalize rotated
  have cycle : MarkovEquivalent ⟨3,front ++ c :: tail⟩ ⟨3,rotated⟩ :=
    .step (.cycle front (c :: tail))
  have move := cycle.trans (normalize_equiv rotated).markov
  have len : sorted.length = (front ++ c :: tail).length := by
    have perm := (normalize_perm rotated).length_eq
    simp [rotated] at perm
    simp only [List.length_append, List.length_cons]
    exact perm.trans (by omega)
  have normal : Normal sorted := by
    refine ⟨normalize_ordered _,?_⟩
    simp [sorted,rotated,normalize_middle_head _ _ isMiddle,isMiddle]
  obtain ⟨v,rest,size,normalV,minimal⟩ := minimize sorted normal
  exact ⟨v,move.trans rest,size.trans len,normalV,minimal⟩

private def tails (last : Fin 3) : Nat → List Indices
  | 0 => [[]]
  | k+1 => (List.finRange 3).flatMap fun i =>
    if last == 2 && i == 0 then [] else (tails i k).map (i :: ·)

private theorem mem_tails (last : Fin 3) (w : Indices) (orderedWord : ordered (last :: w) = true) :
    w ∈ tails last w.length := by
  induction w generalizing last with
  | nil => exact List.mem_cons_self
  | cons i w ih =>
    have next := Bool.and_eq_true_iff.mp orderedWord
    have allowed : (last == 2 && i == 0) = false := by
      cases h : (last == 2 && i == 0)
      · rfl
      · simp [h] at next
    change i :: w ∈ (List.finRange 3).flatMap (fun j =>
      if last == 2 && j == 0 then [] else (tails j w.length).map (j :: ·))
    refine List.mem_flatMap.mpr ⟨i,List.mem_finRange i,?_⟩
    simp only [allowed, Bool.false_eq_true, ite_false]
    exact List.mem_map_of_mem (ih i next.2)

private def eligible (w : Indices) : Bool :=
  (List.finRange 3).all (2 ≤ w.count ·) && ClosurePermutation.cycleCount w == 1

private def canonical (w : Indices) : Bool :=
  (List.range w.length).all fun k =>
    let r := rotate w k
    r.head? != some 1 || code w ≤ code r

/-- Index words of length eleven that are ordered at a middle cut and
minimal among the eligible cyclic rotations. -/
def roots : List Indices := ((tails 1 10).map (1 :: ·)).filter fun w => eligible w && canonical w

/-- Substitute a necessary knot test when enumerating the unsigned orders. -/
def rootsWith (test : Indices → Bool) : List Indices :=
  ((tails 1 10).map (1 :: ·)).filter fun w =>
    (List.finRange 3).all (2 ≤ w.count ·) && test w && canonical w

theorem mem_rootsWith_of_mem_roots (test : Indices → Bool)
    (necessary : ∀ w, ClosurePermutation.cycleCount w = 1 → test w = true)
    {w : Indices} (member : w ∈ roots) : w ∈ rootsWith test := by
  obtain ⟨source, counts, knot, order⟩ := by
    simpa only [roots, eligible, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
      and_assoc] using member
  exact List.mem_filter.mpr ⟨source, by simp only [Bool.and_eq_true]; exact ⟨⟨counts,necessary w knot⟩,order⟩⟩

private theorem tails_append (last : Fin 3) (a b : Nat) :
    tails last (a + b) = (tails last a).flatMap fun front =>
      (tails (front.getLastD last) b).map (front ++ ·) := by
  induction a generalizing last with
  | zero => simp [tails, List.getLastD]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [tails, List.flatMap_assoc]
    apply congrArg ((List.finRange 3).flatMap)
    funext i
    split <;> rename_i allowed
    · simp
    · simp only [List.flatMap_map, List.getLastD_cons]
      rw [ih i, List.map_flatMap]
      simp only [List.map_map, Function.comp_def, List.cons_append]

/-- Initial pieces for checking the unsigned cover in independent batches. -/
def rootPrefixes : List Indices := (tails 1 3).map (1 :: ·)

def rootsFrom (test : Indices → Bool) (front : Indices) : List Indices :=
  ((tails (front.getLastD 1) 7).map (front ++ ·)).filter fun w =>
    (List.finRange 3).all (2 ≤ w.count ·) && test w && canonical w

theorem rootsWith_eq_flatMap (test : Indices → Bool) :
    rootsWith test = rootPrefixes.flatMap (rootsFrom test) := by
  unfold rootsWith rootPrefixes rootsFrom
  rw [show (10 : Nat) = 3 + 7 from rfl, tails_append]
  simp only [List.map_flatMap, List.filter_flatMap, List.flatMap_map, List.getLastD_cons,
    List.map_map, Function.comp_def, List.cons_append]

theorem member_roots (w : Word) (length : w.length = 11) (normal : Normal w)
    (least : IsMinimal w) (knot : IsKnot ⟨3,w⟩)
    (repeatCrossings : ∀ i : Fin 3, 2 ≤ (w.map Crossing.index).count i) :
    w.map Crossing.index ∈ roots := by
  let order := w.map Crossing.index
  have yes : eligible order = true := by
    simp only [eligible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun i _ => repeatCrossings i,
      (closureCount_eq_cycleCount order).symm.trans ((isKnot_iff_closureCount _).mp knot)⟩
  have leastRotation : canonical order = true := by
    apply List.all_eq_true.mpr
    intro cut _
    by_cases atMiddle : (rotate order cut).head? = some 1
    · have low := least (rotate w cut) (rotate_markov w cut) (rotate_length w cut)
        (by rw [Normal, rotate_map]; exact ⟨ordered_rotate order cut normal.1 normal.2,atMiddle⟩)
      rw [rotate_map] at low
      exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true low))
    · simp [atMiddle]
  have source : order ∈ (tails 1 10).map (1 :: ·) := by
    have head : order.head? = some 1 := normal.2
    have size : order.length = 11 := by simp [order,length]
    cases h : order with
    | nil => simp [h] at head
    | cons i tail =>
      have same : i = 1 := by simpa [h] using head
      subst i
      have inside : ordered (1 :: tail) = true := h ▸ normal.1
      have lengthTail : tail.length = 10 := by simp [h] at size; omega
      have ht : tail ∈ tails 1 10 := by
        rw [← lengthTail]
        exact mem_tails 1 tail inside
      exact List.mem_map.mpr ⟨tail, ht, rfl⟩
  change order ∈ roots
  exact List.mem_filter.mpr ⟨source, Bool.and_eq_true_iff.mpr ⟨yes,leastRotation⟩⟩

/-- The replay target predicate for a lower normal order. -/
def lowerTarget (w v : Word) : Bool :=
  v.length == w.length && (List.range v.length).any fun cut =>
    let rotated := rotate v cut
    let sorted := normalize rotated
    (rotated.map Crossing.index).head? == some 1 &&
      decide (code (sorted.map Crossing.index) < code (w.map Crossing.index))

private theorem lowerTarget_sound (w v : Word) (accepted : lowerTarget w v = true) :
    ∃ z : Word, MarkovEquivalent ⟨3,v⟩ ⟨3,z⟩ ∧ z.length = w.length ∧ Normal z ∧
      code (z.map Crossing.index) < code (w.map Crossing.index) := by
  simp only [lowerTarget, Bool.and_eq_true_iff, beq_iff_eq, List.any_eq_true,
    decide_eq_true_eq] at accepted
  obtain ⟨same,cut,_,head,lower⟩ := accepted
  let z := normalize (rotate v cut)
  refine ⟨z,(rotate_markov v cut).trans (normalize_equiv _).markov,
    (normalize_perm _).length_eq.trans ((rotate_length v cut).trans same),
    ⟨normalize_ordered _,?_⟩,lower⟩
  cases h : rotate v cut with
  | nil => simp [h] at head
  | cons c tail =>
    have middle : c.index = 1 := by simpa [h] using head
    simp [z,h,normalize_middle_head _ _ middle,middle]

/-- Every checked downward replay fails on a least-order representative. -/
theorem checkTo_lower_eq_false (w : Word) (minimal : IsMinimal w) (edits : List (Edit 3)) :
    checkTo w (lowerTarget w) edits = false := by
  cases h : checkTo w (lowerTarget w) edits
  · rfl
  · obtain ⟨v,move,goal⟩ := checkTo_sound h
    obtain ⟨z,last,len,normal,lower⟩ := lowerTarget_sound w v goal
    have bound := minimal z (move.trans last) len normal
    omega

end Jones.FourStrandMinimalOrder
