import Proofs.FourStrandBlockOrder
import Proofs.CoxeterClosureComponents

/-!
# Cyclic block-ordered representatives for the four-strand nine-crossing case

Cut at a middle crossing, order each block of distant outer generators,
and choose an unsigned cyclic representative. Sign assignments only
need one sign per run of consecutive equal indices.
-/

namespace Jones.FourStrandNine

open FourStrandBlockOrder CoxeterBraid

abbrev Indices := List (Fin 3)
abbrev Word := BraidWord 3

private def indices : Nat → List Indices
  | 0 => [[]]
  | n+1 => (List.finRange 3).flatMap fun i => (indices n).map (i :: ·)

private theorem mem_indices (w : Indices) : w ∈ indices w.length := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons i w ih =>
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map_of_mem ih⟩

private def rotate (w : List α) (cut : Nat) : List α := w.drop cut ++ w.take cut

private theorem rotate_markov (w : Word) (cut : Nat) :
    MarkovEquivalent ⟨3,w⟩ ⟨3,rotate w cut⟩ := by
  have move := MarkovStep.cycle (w.take cut) (w.drop cut)
  rw [List.take_append_drop] at move
  exact .step move

private def code (w : Indices) : Nat := w.foldl (fun acc i => 3*acc + i.val) 0

private def eligible (w : Indices) : Bool :=
  ordered w && (List.finRange 3).all (2 ≤ w.count ·) && ClosurePermutation.cycleCount w == 1

private def canonical (w : Indices) : Bool :=
  (List.range w.length).all fun k =>
    let r := rotate w k
    r.head? != some 1 || code w ≤ code r

private def selected (w : Indices) : Bool :=
  w.head? == some 1 && eligible w && canonical w

/-- The selected cyclic representatives of eligible index words. -/
def roots : List Indices := ((indices 8).map (1 :: ·)).filter selected

private def covered (w : Indices) : Bool :=
  !eligible w || (List.range w.length).any fun k => selected (rotate w k)

set_option maxHeartbeats 1500000 in
private theorem cover_chunk (i j : Fin 3) :
    (indices 6).all (fun tail => covered (1 :: i :: j :: tail)) = true := by
  rcases TL₄.fin_three i with rfl | rfl | rfl <;>
    rcases TL₄.fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem member_roots (w : Indices) (nine : w.length = 9) (accept : selected w = true) :
    w ∈ roots := by
  cases w with
  | nil => simp at nine
  | cons i w =>
    have head : i = 1 := by
      have h := accept
      simp only [selected,Bool.and_eq_true,List.head?_cons,beq_iff_eq,Option.some.injEq] at h
      exact h.1.1
    subst i
    have eight : w.length = 8 := by simp at nine; omega
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem (eight ▸ mem_indices w),accept⟩

private theorem coverage (w : Indices) (nine : (1 :: w).length = 9)
    (keep : eligible (1 :: w) = true) :
    ∃ cut, rotate (1 :: w) cut ∈ roots := by
  rcases w with _ | ⟨i,_ | ⟨j,w⟩⟩ <;> simp only [List.length_cons,List.length_nil] at nine
  all_goals try omega
  have six : w.length = 6 := by omega
  have accepted := List.all_eq_true.mp (cover_chunk i j) w (six ▸ mem_indices w)
  simp only [covered,keep,Bool.not_true,Bool.false_or] at accepted
  obtain ⟨cut,_,selectedCut⟩ := List.any_eq_true.mp accepted
  have rotatedLength : (rotate (1 :: i :: j :: w) cut).length = 9 := by
    simp [rotate,List.length_take,List.length_drop]
    omega
  exact ⟨cut,member_roots _ rotatedLength selectedCut⟩

/-- Every nine-crossing knot with no singleton generators has a
Markov-equivalent representative with index word in the cyclic list. -/
theorem normalization (w : Word) (nine : w.length = 9)
    (knot : IsKnot ⟨3,w⟩) (repeatCrossings : ∀ i : Fin 3, 2 ≤ (w.map Crossing.index).count i) :
    ∃ representative : Word, MarkovEquivalent ⟨3,w⟩ ⟨3,representative⟩ ∧
      representative.map Crossing.index ∈ roots := by
  have hasMiddle : (1 : Fin 3) ∈ w.map Crossing.index :=
    List.count_pos_iff.mp (by have := repeatCrossings 1; omega)
  obtain ⟨c,member,isMiddle⟩ := List.mem_map.mp hasMiddle
  obtain ⟨front,tail,rfl⟩ := List.append_of_mem member
  let rotated := c :: (tail ++ front)
  let sorted := normalize rotated
  have cycle : MarkovEquivalent ⟨3,front ++ c :: tail⟩ ⟨3,rotated⟩ :=
    .step (.cycle front (c :: tail))
  have move := cycle.trans (normalize_equiv rotated).markov
  have perm : sorted.Perm (front ++ c :: tail) := by
    apply (normalize_perm rotated).trans
    exact List.perm_append_comm (l₁ := c :: tail) (l₂ := front)
  have hlen : (sorted.map Crossing.index).length = 9 := by
    simpa only [List.length_map] using perm.length_eq.trans nine
  have count : ClosurePermutation.cycleCount (sorted.map Crossing.index) = 1 := by
    rw [← closureCount_eq_cycleCount, ← closureCount_markov move]
    exact (isKnot_iff_closureCount _).mp knot
  have ok : eligible (sorted.map Crossing.index) = true := by
    simp only [eligible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨normalize_ordered _,fun i _ => ?_⟩,count⟩
    rw [(perm.map Crossing.index).count_eq]
    exact repeatCrossings i
  have head : sorted.map Crossing.index = 1 :: (normalize (tail ++ front)).map Crossing.index := by
    simp [sorted,rotated,normalize_middle_head _ _ isMiddle,isMiddle]
  obtain ⟨cut,root⟩ := coverage _ (head ▸ hlen) (head ▸ ok)
  rw [← head] at root
  exact ⟨rotate sorted cut,move.trans (rotate_markov sorted cut),
    by simpa [rotate,List.map_append,List.map_drop,List.map_take] using root⟩

private def extendSigns (i : Fin 3) (w : Word) : List Word :=
  match w with
  | [] => [[⟨i,.positive⟩],[⟨i,.negative⟩]]
  | c :: _ =>
    if c.index = i then [⟨i,c.sign⟩ :: w]
    else [⟨i,.positive⟩ :: w,⟨i,.negative⟩ :: w]

/-- Signings that are constant on every run of a single generator. -/
def signed : Indices → List Word
  | [] => [[]]
  | i :: is => (signed is).flatMap (extendSigns i)

/-- A word either belongs to the run-sign list or shortens by cancellation. -/
theorem signed_or_cancel (w : Word) :
    w ∈ signed (w.map Crossing.index) ∨ ∃ small : Word, small.length+2 = w.length ∧
      SignedArtin.Equivalent w small := by
  induction w with
  | nil => exact .inl List.mem_cons_self
  | cons c w ih =>
    rcases ih with eligible | ⟨small,len,move⟩
    · obtain ⟨i,s⟩ := c
      cases w with
      | nil => cases s <;> exact .inl (by simp [signed,extendSigns])
      | cons d w =>
        rw [show signed ((⟨i,s⟩ :: d :: w).map Crossing.index) =
          (signed ((d :: w).map Crossing.index)).flatMap (extendSigns i) from rfl]
        by_cases sameIndex : d.index = i
        · by_cases sameSign : d.sign = s
          · exact .inl (List.mem_flatMap.mpr ⟨d :: w,eligible,by simp [extendSigns,sameIndex,sameSign]⟩)
          · have pair : d = ⟨i,s.flip⟩ := by
              cases d with
              | mk j t =>
                change j = i at sameIndex
                subst j
                cases s <;> cases t <;> simp_all [Sign.flip]
            exact .inr ⟨w,by simp,by
              rw [pair]
              exact .step (.context [] w (.cancel i s))⟩
        · exact .inl (List.mem_flatMap.mpr ⟨d :: w,eligible,by cases s <;> simp [extendSigns,sameIndex]⟩)
    · exact .inr ⟨c :: small,by simp; omega,by simpa using move.context [c] []⟩

end Jones.FourStrandNine
