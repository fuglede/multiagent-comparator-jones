import Proofs.DoubledPasses
import Proofs.DoubledOverlapObstruction

/-!
# Generator orders for two passes on six or seven strands

For a single pass, it suffices to retain the relative order of each
neighboring pair. The representatives insert each next generator
at the front or back, giving sixteen orders at five gaps and
thirty-two at six gaps.
-/

namespace Jones.AdjacentProjection

open OverlapPartition SignedArtin

local infix:50 " ≈ₐ " => Equivalent

private def projectedIndices (i j : Fin n) (order : List (Fin n)) : List (Fin n) :=
  order.filter fun k => decide (k = i ∨ k = j)

private theorem projectedIndices_symm (i j : Fin n) (order : List (Fin n)) :
    projectedIndices i j order = projectedIndices j i order := by
  apply List.filter_congr
  intro k _
  simp [or_comm]

private theorem projectedIndices_single (order : List (Fin n)) (i : Fin n)
    (once : order.count i = 1) : projectedIndices i i order = [i] := by
  have eqFilter : projectedIndices i i order = order.filter (· == i) := by
    apply List.filter_congr
    intro k _
    by_cases h : k = i
    · simp [h]
    · rw [beq_eq_false_iff_ne.mpr h]
      simp [h]
  rw [eqFilter]
  have length := (List.count_eq_length_filter (a := i) (l := order)).symm.trans once
  obtain ⟨k,eq⟩ := List.length_eq_one_iff.mp length
  have member : k ∈ order.filter (· == i) := by rw [eq]; exact List.mem_cons_self
  have same := beq_iff_eq.mp (List.mem_filter.mp member).2
  rw [eq,same]

private def insertions (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: rest => (a :: b :: rest) :: (insertions a rest).map (b :: ·)

private theorem mem_insertions (a : α) (pre post : List α) :
    pre ++ a :: post ∈ insertions a (pre ++ post) := by
  induction pre with
  | nil => cases post <;> exact List.mem_cons_self
  | cons b tail ih =>
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem ih)

private def permutations : List α → List (List α)
  | [] => [[]]
  | a :: rest => (permutations rest).flatMap (insertions a)

private theorem mem_permutations {u v : List α} (perm : u.Perm v) : v ∈ permutations u := by
  induction u generalizing v with
  | nil =>
    have empty : v = [] := List.eq_nil_of_length_eq_zero (by simpa using perm.length_eq.symm)
    rw [empty]
    exact List.mem_cons_self
  | cons a rest ih =>
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem (perm.mem_iff.mp (List.mem_cons_self (a := a)))
    have tail : rest.Perm (pre ++ post) :=
      (perm.trans List.perm_middle).cons_inv
    exact List.mem_flatMap.mpr ⟨pre ++ post,ih tail,mem_insertions a pre post⟩

private abbrev Order := List (Fin 6)

private def register (orders : List (List (Fin n))) (i : Fin n) : List (List (Fin n)) :=
  orders.flatMap fun order => [i :: order, order ++ [i]]

/-- The order representatives at six gaps, formed by inserting each next
index at one of the two ends of the order. -/
def sixGapOrders : List Order := ([1,2,3,4,5] : Order).foldl register [[0]]

theorem sixGapOrders_length : sixGapOrders.length = 32 := by decide +kernel

private def adjacentSignature (order : List (Fin (n+1))) : List (List (Fin (n+1))) :=
  (List.finRange n).map fun k => projectedIndices k.castSucc k.succ order

/-- The sixteen orders at five gaps, obtained by inserting each next
index at the front or back. -/
def fiveGapOrders : List (List (Fin 5)) := ([1,2,3,4] : List (Fin 5)).foldl register [[0]]

theorem fiveGapOrders_length : fiveGapOrders.length = 16 := by decide +kernel

private def coversOrders (reps : List (List (Fin (n+1)))) : Bool :=
  (permutations (List.finRange (n+1))).all fun order =>
    (reps.map adjacentSignature).contains (adjacentSignature order)

set_option maxHeartbeats 500000 in
private theorem signature_coverage : coversOrders sixGapOrders = true := by
  decide +kernel

private theorem counts_sixGapOrders :
    sixGapOrders.all (fun order => (List.finRange 6).all (fun i => order.count i == 1)) = true := by
  decide +kernel

/-- Every representative visits each gap once. -/
theorem sixGapOrders_count (order : Order) (listed : order ∈ sixGapOrders) (i : Fin 6) :
    order.count i = 1 :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp counts_sixGapOrders order listed)
    i (List.mem_finRange i))

private theorem matching_order (reps : List (List (Fin (n+1)))) (covered : coversOrders reps = true)
    (baseCount : ∀ i : Fin (n+1), (List.finRange (n+1)).count i = 1)
    (repCount : ∀ rep ∈ reps, ∀ i : Fin (n+1), rep.count i = 1)
    (order : List (Fin (n+1))) (once : ∀ i, order.count i = 1) :
    ∃ rep ∈ reps, ∀ i j : Fin (n+1), Near i j →
      projectedIndices i j order = projectedIndices i j rep := by
  have perm : (List.finRange (n+1)).Perm order :=
    List.perm_iff_count.mpr (fun i => (baseCount i).trans (once i).symm)
  have found := List.all_eq_true.mp covered order (mem_permutations perm)
  have footprint := List.contains_iff_mem.mp found
  obtain ⟨rep,listed,signature⟩ := List.mem_map.mp footprint
  have pairs := List.map_inj_left.mp signature
  have onceRep := repCount rep listed
  refine ⟨rep,listed,?_⟩
  have adjacent (i j : Fin (n+1)) (edge : i.val+1 = j.val) :
      projectedIndices i j order = projectedIndices i j rep := by
    let k : Fin n := ⟨i.val,by have := j.isLt; omega⟩
    have low : k.castSucc = i := rfl
    have high : k.succ = j := Fin.ext edge
    simpa only [low,high] using (pairs k (List.mem_finRange k)).symm
  intro i j near
  unfold Near at near
  have casesIndex : i = j ∨ i.val+1 = j.val ∨ j.val+1 = i.val := by
    by_cases same : i.val = j.val
    · exact .inl (Fin.ext same)
    · exact .inr (by omega)
  rcases casesIndex with rfl | edge | edge
  · rw [projectedIndices_single order i (once i),projectedIndices_single rep i (onceRep i)]
  · exact adjacent i j edge
  · rw [projectedIndices_symm i j order,projectedIndices_symm i j rep]
    exact adjacent j i edge

private theorem pass_representative (reps : List (List (Fin (n+1)))) (covered : coversOrders reps = true)
    (baseCount : ∀ i : Fin (n+1), (List.finRange (n+1)).count i = 1)
    (repCount : ∀ rep ∈ reps, ∀ i : Fin (n+1), rep.count i = 1)
    (order : List (Fin (n+1))) (once : ∀ i, order.count i = 1)
    (first last : Fin (n+1) → Sign) :
    ∃ rep ∈ reps,
      let a := signedWord first order ++ signedWord last order
      let b := signedWord first rep ++ signedWord last rep
      (∀ i j : Fin (n+1), Near i j → project i j a = project i j b) ∧ a ≈ₐ b := by
  obtain ⟨rep,listed,matchOrder⟩ := matching_order reps covered baseCount repCount order once
  refine ⟨rep,listed,?_⟩
  have projections (i j : Fin (n+1)) (near : Near i j) :
      project i j (signedWord first order ++ signedWord last order) =
        project i j (signedWord first rep ++ signedWord last rep) := by
    simp only [project_append,project_signedWord]
    rw [show order.filter (fun k => decide (k = i ∨ k = j)) =
      rep.filter (fun k => decide (k = i ∨ k = j)) from matchOrder i j near]
  exact ⟨projections,equivalent_of_projections _ _ projections⟩

/-- Two passes on six gaps can be put in one of the thirty-two orders
using signed distant commutations, with full signed projections unchanged. -/
theorem sixGap_pass_representative (order : Order) (once : ∀ i : Fin 6, order.count i = 1)
    (first last : Fin 6 → Sign) :
    ∃ rep ∈ sixGapOrders,
      let a := signedWord first order ++ signedWord last order
      let b := signedWord first rep ++ signedWord last rep
      (∀ i j : Fin 6, Near i j → project i j a = project i j b) ∧ a ≈ₐ b :=
  pass_representative sixGapOrders signature_coverage (by decide +kernel)
    sixGapOrders_count order once first last

/-- Every five-gap order visits each gap once. -/
theorem fiveGapOrders_count (order : List (Fin 5)) (listed : order ∈ fiveGapOrders) (i : Fin 5) :
    order.count i = 1 := by
  have check : fiveGapOrders.all (fun order => (List.finRange 5).all (fun i => order.count i == 1)) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp check order listed) i (List.mem_finRange i))

/-- Two passes on five gaps can be put in one of the sixteen orders
using signed distant commutations. -/
theorem fiveGap_pass_representative (order : List (Fin 5)) (once : ∀ i : Fin 5, order.count i = 1)
    (first last : Fin 5 → Sign) :
    ∃ rep ∈ fiveGapOrders,
      SignedArtin.Equivalent (signedWord first order ++ signedWord last order)
        (signedWord first rep ++ signedWord last rep) := by
  obtain ⟨rep,listed,_,move⟩ :=
    pass_representative fiveGapOrders (by decide +kernel) (by decide +kernel)
      fiveGapOrders_count order once first last
  exact ⟨rep,listed,move⟩

/-- A seven-strand word in the doubled unit-Jones knot family either
narrows or has the two-pass form among the thirty-two unsigned orders.
Only the middle two signs in each pass are unrestricted. -/
theorem seven_strand_pass_reduction (w : BraidWord 6) (knot : IsKnot ⟨6,w⟩)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 6, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small) ∨
    ∃ order ∈ sixGapOrders, ∃ first last : Fin 6 → Sign, ∃ left right : Sign,
      first 0 = left ∧ first 1 = left.flip ∧ first 4 = right.flip ∧ first 5 = right ∧
      last 0 = left ∧ last 1 = left.flip ∧ last 4 = right.flip ∧ last 5 = right ∧
      w ≈ₐ signedWord first order ++ signedWord last order := by
  rcases seven_strand_reduction w knot unit double with move | ⟨inter,left,right,h0,h1,h4,h5⟩
  · exact .inl move
  obtain ⟨order,first,last,once,trace,commute⟩ := interleaved_two_passes w double inter
  have original (i : Fin 6) (c : Crossing 6)
      (inPass : c ∈ signedWord first order ++ signedWord last order) (index : c.index = i) : c ∈ w := by
    have proj : c ∈ project i i (signedWord first order ++ signedWord last order) :=
      (mem_project ..).mpr ⟨inPass,.inl index⟩
    rw [← trace i i ⟨Nat.le_succ _,Nat.le_succ _⟩] at proj
    exact (mem_project ..).mp proj |>.1
  have inOrder (i : Fin 6) : i ∈ order := List.count_pos_iff.mp (by rw [once i]; decide)
  have firstMem (i : Fin 6) : (⟨i,first i⟩ : Crossing 6) ∈ w :=
    original i _ (List.mem_append_left _ (List.mem_map_of_mem (inOrder i))) rfl
  have lastMem (i : Fin 6) : (⟨i,last i⟩ : Crossing 6) ∈ w :=
    original i _ (List.mem_append_right _ (List.mem_map_of_mem (inOrder i))) rfl
  obtain ⟨rep,listed,_,canonical⟩ := sixGap_pass_representative order once first last
  exact .inr ⟨rep,listed,first,last,left,right,
    h0 _ (firstMem 0) rfl, h1 _ (firstMem 1) rfl, h4 _ (firstMem 4) rfl, h5 _ (firstMem 5) rfl,
    h0 _ (lastMem 0) rfl, h1 _ (lastMem 1) rfl, h4 _ (lastMem 4) rfl, h5 _ (lastMem 5) rfl,
    commute.trans canonical⟩

end Jones.AdjacentProjection
