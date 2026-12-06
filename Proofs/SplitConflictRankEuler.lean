import Proofs.SplitConflictRank
import Proofs.CompleteLoopCorner
import Proofs.SingletonSplitEuler

/-! Compute every all-loop corner coefficient from the bipartite conflict matrix. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube

/-- The Euler weight of a selection computed from its two side sizes
and the rank of the corresponding conflict submatrix. -/
noncomputable def cornerConflictRankWeight (b : Braid) (base : Bool) (q : Int) (initialCircles : Nat)
    (left right : List (Fin b.word.length)) : Int :=
  let count := (left ++ right).length
  let height := if base then b.word.length - count else count
  let circles := initialCircles + count - 2 * cornerConflictRank b base left right
  paritySign (homologicalDegree b.word height) *
    labelCoefficient (circles - 1) (q - quantumShift b.word height)

theorem cornerConflictRankWeight_eq_cubeEulerTerm (b : Braid) (base side : Bool) (q : Int)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side) :
    cornerConflictRankWeight b base q (componentCount (cornerRows b.word base)) left right =
      cubeEulerTerm b.word q (switchedCode base (left ++ right)) := by
  have count := corner_loop_switch_count_eq_conflict_rank b base side left right nd leftSide rightSide
  have circles : componentCount (cornerRows b.word base) + (left ++ right).length -
      2 * cornerConflictRank b base left right = componentCount (rows b.word (switchedCode base (left ++ right))) := by
    omega
  dsimp only [cornerConflictRankWeight, cubeEulerTerm]
  rw [codeHeight_switched_of_nodup base (left ++ right) nd, circles]

theorem sumOverSubsets_eq_corner_conflict_rank_sum (b : Braid) (base side : Bool) (q : Int)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side) :
    sumOverSubsets (fun chosen => cubeEulerTerm b.word q (switchedCode base chosen)) (left ++ right) =
      sumOverSubsets (fun selectedLeft => sumOverSubsets
        (cornerConflictRankWeight b base q (componentCount (cornerRows b.word base)) selectedLeft) right) left := by
  rw [subsetSum_append]
  apply subsetSum_congr_sublist left
  intro selectedLeft subLeft
  apply subsetSum_congr_sublist right
  intro selectedRight subRight
  exact (cornerConflictRankWeight_eq_cubeEulerTerm b base side q selectedLeft selectedRight
    ((subLeft.append subRight).nodup nd)
    (fun i hi => leftSide i (subLeft.subset hi))
    (fun j hj => rightSide j (subRight.subset hj))).symm

/-- At an all-loop corner, every reduced cube Euler coefficient is a
signed sum using only conflict submatrix ranks and the initial circle count. -/
theorem euler_eq_corner_conflict_rank_sum (b : Braid) (base side : Bool) (q : Int)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    let left := cornerLoopSide b base side
    let right := cornerLoopSide b base (!side)
    reducedChainEulerCoefficient b q = sumOverSubsets (fun selectedLeft =>
      sumOverSubsets (cornerConflictRankWeight b base q (componentCount (cornerRows b.word base)) selectedLeft) right) left := by
  let weight (chosen : List (Fin b.word.length)) := cubeEulerTerm b.word q (switchedCode base chosen)
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have partition := all_loops_side_partition b base side allLoops
  have distinct := partition.nodup_iff.mpr (List.nodup_finRange _)
  have stable {xs ys : List (Fin b.word.length)} (p : xs.Perm ys) : weight xs = weight ys := by
    unfold weight
    rw [switched_of_perm base p]
  rw [euler_eq_corner_subset_sum, ← subsetSum_perm partition _ stable]
  exact sumOverSubsets_eq_corner_conflict_rank_sum b base side q left right distinct
    (fun _ hi => mem_cornerLoopSide.mp hi) (fun _ hj => mem_cornerLoopSide.mp hj)

theorem euler_eq_corner_conflict_rank_sum_of_knot (b : Braid) (knot : IsKnot b) (base side : Bool) (q : Int)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    let left := cornerLoopSide b base side
    let right := cornerLoopSide b base (!side)
    reducedChainEulerCoefficient b q = sumOverSubsets (fun selectedLeft =>
      sumOverSubsets (cornerConflictRankWeight b base q 1 selectedLeft) right) left := by
  rw [euler_eq_corner_conflict_rank_sum b base side q allLoops,
    corner_circleCount_eq_one_of_all_loops b knot base allLoops]

end Jones.Khovanov.Adequacy
