import Proofs.AllLoopCapRank
import Proofs.CornerMergeWitnesses

/-! Restrictions on the position of a surviving Jones coefficient
at a one-circle corner. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube

/-- At a one-circle all-loop corner, the difference between the two
raw quantum degrees is twice the crossing count minus twice the
conflict rank. -/
theorem all_loop_endpoint_difference (b : Braid) (base side : Bool)
    (oneCircle : componentCount (cornerRows b.word base) = 1)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    upperDegree b - lowerDegree b = 2 * ((b.word.length : Int) -
      cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side))) := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have part := all_loops_side_partition b base side allLoops
  have count := corner_loop_switch_count_eq_conflict_rank b base side left right
    (part.nodup_iff.mpr (List.nodup_finRange _))
    (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp)
  have opposite : switchedCode base (List.finRange b.word.length) = fun _ => !base := by
    funext j
    simp [switchedCode]
  rw [switched_of_perm base part, part.length_eq, opposite, oneCircle, List.length_finRange] at count
  change componentCount (cornerRows b.word (!base)) + 2 * cornerConflictRank b base left right =
    1 + b.word.length at count
  have positive := componentCount_positive (cornerRows b.word (!base))
  change upperDegree b - lowerDegree b = 2 * ((b.word.length : Int) - cornerConflictRank b base left right)
  cases base <;> simp only [Bool.not_false, Bool.not_true, cornerRows] at count oneCircle positive <;>
    simp only [upperDegree, lowerDegree, freeCircles_const_code, oneCircle, Nat.sub_self, Int.natCast_zero,
      quantumShift, homologicalDegree] <;> omega

/-- For a unit-Jones knot, the distance short of the full crossing count
of a surviving inward offset is a multiple of three. Its size bounds
the word length in terms of the rank. -/
theorem unit_all_loop_surviving_offset (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (unit : jonesCoefficient b = oneCoefficient)
    (loss : Nat) (within : loss ≤ b.word.length)
    (survives : reducedChainEulerCoefficient b (inwardQuantum b base (b.word.length-loss)) ≠ 0) :
    ∃ k : Nat, loss = 3*k ∧
      cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) ≤ loss ∧
      b.word.length ≤ 4 * (cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) + k) := by
  let rank := cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side))
  let caps := (cornerCapCrossings b base).length
  let q := inwardQuantum b base (b.word.length-loss)
  have oneCircle := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have qEq := cornerQuantum_of_one_circle b base oneCircle
  have lengthBound := cornerCaps_le_gaps_add_twice_rank b base side oneCircle allLoops
  have twice := GeneratorRepetition.length_ge_twice_gaps_of_no_singletons b knot
    (fun i once => by have copies := multiple i; omega)
  have support : rank ≤ loss := by
    apply Classical.byContradiction
    intro off
    have breadth := all_loop_endpoint_difference b base side oneCircle allLoops
    have far : if !base then upperDegree b < q else q < lowerDegree b := by
      change upperDegree b - lowerDegree b = 2 * ((b.word.length : Int)-rank) at breadth
      cases base <;> simp only [q, inwardQuantum, cornerQuantum, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true] <;> omega
    have outside : if !base then cornerQuantum b (!base) < q else q < cornerQuantum b (!base) := by
      cases base <;> simpa [cornerQuantum] using far
    exact survives (corner_euler_zero_beyond b (!base) q outside)
  change reducedChainEulerCoefficient b q ≠ 0 at survives
  rw [(jonesCoefficient_eq_one_iff b).mp unit, oneCoefficient] at survives
  have atZero : q = 0 := by
    apply Classical.byContradiction
    intro off
    exact survives (ite_eq_right off)
  have balance : 3*caps + 2*loss = 3*b.word.length := by
    change cornerQuantum b base + (if base then -(2*((b.word.length-loss : Nat) : Int))
      else 2*((b.word.length-loss : Nat) : Int)) = 0 at atZero
    change cornerQuantum b base = if base then 3*(caps : Int)-b.word.length
      else (b.word.length : Int)-3*caps at qEq
    cases base <;> simp only [Bool.false_eq_true, ite_false, ite_true] at atZero qEq <;> omega
  change caps ≤ b.gaps + 2*rank at lengthBound
  refine ⟨loss/3, by omega, support, ?_⟩
  change b.word.length ≤ 4*(rank+loss/3)
  omega

/-- For rank-three unit-Jones knots longer than sixteen crossings,
the six farthest inward offsets up to the crossing count vanish. -/
theorem rank_three_far_coefficients_zero (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (unit : jonesCoefficient b = oneCoefficient)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 3)
    (long : 16 < b.word.length) (loss : Nat) (near : loss ≤ 5) :
    reducedChainEulerCoefficient b (inwardQuantum b base (b.word.length-loss)) = 0 := by
  apply Classical.byContradiction
  intro survives
  obtain ⟨k, lossEq, lower, upper⟩ :=
    unit_all_loop_surviving_offset b knot base side allLoops multiple unit loss (by omega) survives
  rw [rank] at lower upper
  omega

/-- The number of vertical smoothings is twice the integer that
determines the surviving inward offset of a unit-Jones knot. -/
theorem unit_all_loop_vertical_count (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ k : Nat, (cornerCapCrossings b base).length + 2*k = b.word.length ∧
      cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) ≤ 3*k ∧
      b.word.length ≤ 4 * (cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) + k) := by
  let caps := (cornerCapCrossings b base).length
  have one := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have capShape := cornerCaps_eq_gaps_add_twice_merges b base one
  obtain ⟨splits, equal⟩ := capShape
  change caps = b.gaps + 2*splits at equal
  have parity := quantumParity_knot b knot
  rw [quantumParity_writhe_gaps] at parity
  have full := length_eq_writhe_add b.word
  have capBound : caps ≤ b.word.length := by
    change (cornerCapCrossings b base).length ≤ b.word.length
    rw [cornerCapCrossings_length]
    have negativeBound : negativeCrossings b.word ≤ b.word.length := List.length_filter_le _ _
    split <;> omega
  let k := (b.word.length-caps)/2
  have shape : caps+2*k = b.word.length := by dsimp [k]; omega
  have q := cornerQuantum_of_one_circle b base one
  change cornerQuantum b base =
    if base then 3*(caps : Int)-b.word.length else (b.word.length : Int)-3*caps at q
  have qside : ¬ (if base then cornerQuantum b base < 0 else 0 < cornerQuantum b base) := by
    intro beyond
    have zero := corner_euler_zero_beyond b base 0 beyond
    rw [(jonesCoefficient_eq_one_iff b).mp unit] at zero
    simp [oneCoefficient] at zero
  have within : 3*k ≤ b.word.length := by
    cases base <;> simp only [Bool.false_eq_true, ite_false, ite_true] at q qside <;> omega
  have degree : inwardQuantum b base (b.word.length-3*k) = 0 := by
    cases base <;> simp only [inwardQuantum, Bool.false_eq_true, ite_false, ite_true] at q ⊢ <;> omega
  have survives : reducedChainEulerCoefficient b (inwardQuantum b base (b.word.length-3*k)) ≠ 0 := by
    rw [degree, (jonesCoefficient_eq_one_iff b).mp unit]
    decide
  obtain ⟨a, aEq, lower, upper⟩ :=
    unit_all_loop_surviving_offset b knot base side allLoops multiple unit (3*k) within survives
  have ka : a = k := by omega
  exact ⟨k,shape,lower,by simpa only [ka] using upper⟩

/-- A rank-three unit-Jones knot longer than sixteen crossings has at
least four vertical smoothings at a repeated-generator all-loop corner. -/
theorem rank_three_long_has_four_vertical (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (unit : jonesCoefficient b = oneCoefficient)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 3)
    (long : 16 < b.word.length) :
    (cornerCapCrossings b base).length + 4 ≤ b.word.length := by
  obtain ⟨k,vertical,_,upper⟩ := unit_all_loop_vertical_count b knot base side allLoops multiple unit
  rw [rank] at upper
  omega

end Jones.Khovanov.Adequacy
