import Proofs.IsolatedLoopEuler
import Proofs.SplitConflictRankEuler

/-! Factor isolated crossings from the conflict-rank Euler sum at an all-loop corner. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube

/-- After summing out a set of isolated crossings at an all-loop corner, the
remaining reduced Euler sum depends on the conflict ranks of the retained sides. -/
theorem euler_eq_conflict_rank_sum_after_removing_isolated (b : Braid) (knot : IsKnot b)
    (base side : Bool) (q : Int) (removed left right : List (Fin b.word.length))
    (partition : (removed ++ (left ++ right)).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side) :
    let shifted := q + (if base then 2 else -2) * removed.length
    reducedChainEulerCoefficient b q = paritySign (removed.length : Int) *
      sumOverSubsets (fun selectedLeft => sumOverSubsets
        (cornerConflictRankWeight b base shifted 1 selectedLeft) right) left := by
  have loops (j) (hj : j ∈ removed ++ (left ++ right)) : CornerLoop b base j := by
    rcases List.mem_append.mp hj with hi | hc
    · exact (isolated j hi).1
    rcases List.mem_append.mp hc with hi | hi
    · exact (leftSide j hi).1
    · exact (rightSide j hi).1
  have allLoops (j) : CornerLoop b base j := loops j (partition.mem_iff.mpr (List.mem_finRange j))
  have nd := partition.nodup_iff.mpr (List.nodup_finRange _)
  have retainedND := (List.sublist_append_right removed (left ++ right)).nodup nd
  have oneCircle := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  dsimp only
  rw [euler_eq_subset_sum_after_removing_isolated b base q removed (left ++ right) partition isolated
      (fun j hj => loops j (List.mem_append_right _ hj)),
    sumOverSubsets_eq_corner_conflict_rank_sum b base side _ left right retainedND leftSide rightSide, oneCircle]

end Jones.Khovanov.Adequacy
