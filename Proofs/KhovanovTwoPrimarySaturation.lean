import Proofs.KhovanovReducedScalars

/-! Equality in the mod-two and rational rank comparison forces
saturation at two of the integral boundary lattice. -/

namespace Jones.Khovanov.IntegralRank

open UnreducedCube (parity parity_add parity_mul eq_twice_of_parity_false)

variable {α : Type} {k : Nat}

/-- Every cochain whose double is an integral boundary is a boundary. -/
def SaturatedAtTwo (d : (α → Int) → α → Int) : Prop :=
  ∀ v w, d w = (fun t => 2 * v t) → ∃ z, d z = v

theorem SaturatedAtTwo.power {d : (α → Int) → α → Int} (saturated : SaturatedAtTwo d)
    (k : Nat) (v w : α → Int) (boundary : d w = fun t => (2 : Int)^k * v t) : ∃ z, d z = v := by
  induction k generalizing w with
  | zero => exact ⟨w, by simpa using boundary⟩
  | succ k ih =>
    have shape : d w = fun t => 2 * ((2 : Int)^k * v t) := by
      rw [boundary]
      funext t
      rw [Int.pow_succ, Int.mul_comm ((2 : Int)^k) 2, Int.mul_assoc]
    obtain ⟨z, half⟩ := saturated (fun t => (2 : Int)^k * v t) w shape
    exact ih z half

/-- Saturation at two lets every binary cocycle lift to an integral
cocycle. Subtract an even multiple of a preimage of half its differential. -/
theorem SaturatedAtTwo.lift_cycle {d : (α → Int) → α → Int} (saturated : SaturatedAtTwo d)
    (mapAdd : ∀ u v, d (fun t => u t + v t) = fun t => d u t + d v t)
    (mapScale : ∀ (a : Int) v, d (fun t => a * v t) = fun t => a * d v t)
    (binary : Pivot.Complex α) (compatible : ∀ z, (fun t => parity (d z t)) = binary.d (fun t => parity (z t)))
    (v : Pivot.Vector α) (closed : binary.d v = Pivot.zero) :
    ∃ z, d z = (fun _ => 0) ∧ (fun t => parity (z t)) = v := by
  let w : α → Int := fun t => if v t then 1 else 0
  have reduction : (fun t => parity (w t)) = v := by
    funext t
    dsimp only [w]
    cases v t <;> decide
  have even : (fun t => parity (d w t)) = Pivot.zero := by rw [compatible, reduction, closed]
  let half : α → Int := fun t => d w t / 2
  have twice : d w = fun t => 2 * half t := funext (fun t => eq_twice_of_parity_false (congrFun even t))
  obtain ⟨u, preimage⟩ := saturated half w twice
  refine ⟨fun t => w t + (-2 : Int) * u t, ?_, ?_⟩
  · rw [mapAdd, mapScale, twice, preimage]
    funext t
    change 2 * half t + (-2 : Int) * half t = 0
    omega
  · funext t
    rw [parity_add, parity_mul]
    have negativeTwo : parity (-2) = false := by decide
    rw [negativeTwo, Bool.false_and, Bool.xor_false]
    exact congrFun reduction t

private theorem multiple_into_span_of_dependent_extension (v : α → Int) (family : Fin k → α → Int)
    (independent : IntegralIndependent family) (dependent : ¬ IntegralIndependent (Fin.cases v family)) :
    ∃ a : Int, a ≠ 0 ∧ ∃ c : Fin k → Int, integralCombination family c = fun x => a * v x := by
  have witness : ∃ c : Fin (k+1) → Int,
      integralCombination (Fin.cases v family) c = (fun _ => 0) ∧ c ≠ (fun _ => 0) := by
    apply Classical.byContradiction
    intro none
    apply dependent
    intro c relation
    exact Classical.byContradiction (fun h => none ⟨c, relation, h⟩)
  obtain ⟨c, relation, nonzero⟩ := witness
  have atHead : c 0 ≠ 0 := by
    intro head
    have tail : integralCombination family (fun i => c i.succ) = fun _ => 0 := by
      funext x
      have atX := congrFun relation x
      rw [integralCombination_cons, head, Int.zero_mul, Int.zero_add] at atX
      exact atX
    have allZero := independent _ tail
    apply nonzero
    funext j
    exact Fin.cases head (fun i => congrFun allZero i) j
  refine ⟨-c 0, by omega, fun i => c i.succ, funext ?_⟩
  intro x
  have atX := congrFun relation x
  rw [integralCombination_cons] at atX
  change c 0 * v x + integralCombination family (fun i => c i.succ) x = 0 at atX
  rw [Int.neg_mul]
  omega

private theorem odd_multiple_into_span (v : α → Int) (family : Fin k → α → Int)
    (independent : BinaryIndependent (fun i x => parity (family i x)))
    (multiple : ∃ a : Int, a ≠ 0 ∧ ∃ c : Fin k → Int, integralCombination family c = fun x => a * v x) :
    ∃ a : Int, a % 2 = 1 ∧ ∃ c : Fin k → Int, integralCombination family c = fun x => a * v x := by
  have normalize (size : Nat) : ∀ (a : Int), a.natAbs ≤ size → a ≠ 0 → ∀ c : Fin k → Int,
      integralCombination family c = (fun x => a * v x) →
      ∃ multiplier : Int, multiplier % 2 = 1 ∧ ∃ coeff : Fin k → Int,
        integralCombination family coeff = fun x => multiplier * v x := by
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro a bound nonzero c relation
      by_cases odd : a % 2 = 1
      · exact ⟨a, odd, c, relation⟩
      · have even : parity a = false := Bool.eq_false_iff.mpr (fun h => odd (beq_iff_eq.mp h))
        have coeffEven : (fun i => parity (c i)) = Pivot.zero := by
          apply independent
          rw [← parity_integralCombination, relation]
          funext x
          rw [parity_mul, even]
          rfl
        let half : Fin k → Int := fun i => c i / 2
        let b := a / 2
        have aEq : a = 2*b := eq_twice_of_parity_false even
        have cEq : c = fun i => 2 * half i :=
          funext (fun i => eq_twice_of_parity_false (congrFun coeffEven i))
        have halfRelation : integralCombination family half = fun x => b * v x := by
          rw [cEq, integralCombination_double, aEq] at relation
          funext x
          have atX := congrFun relation x
          change 2 * integralCombination family half x = (2 * b) * v x at atX
          rw [Int.mul_assoc] at atX
          omega
        have bNonzero : b ≠ 0 := by omega
        have absEq := congrArg Int.natAbs aEq
        rw [Int.natAbs_mul] at absEq
        change a.natAbs = 2 * b.natAbs at absEq
        have positive : 0 < b.natAbs := Int.natAbs_pos.mpr bNonzero
        have smaller : b.natAbs < size := by omega
        exact ih b.natAbs smaller b (Nat.le_refl _) bNonzero half halfRelation
  obtain ⟨a, nonzero, c, relation⟩ := multiple
  exact normalize a.natAbs a (Nat.le_refl _) nonzero c relation

/-- When a family of integral boundaries is independent modulo two
and no additional rational boundary direction fits, their span is
saturated at two. -/
theorem boundary_saturated_at_two {α : Type} [DecidableEq α] (basis : List α) (complete : ∀ t, t ∈ basis)
    (d : (α → Int) → α → Int) (squareZero : ∀ v, d (d v) = fun _ => 0)
    (mapZero : d (fun _ => 0) = fun _ => 0)
    (mapAdd : ∀ u v, d (fun t => u t + v t) = fun t => d u t + d v t)
    (mapScale : ∀ (a : Int) v, d (fun t => a * v t) = fun t => a * d v t)
    {k r : Nat} (preimages : Fin k → α → Int)
    (binary : BinaryIndependent (fun i t => parity (d (preimages i) t)))
    (cycles : Fin r → α → Int) (classes : IndependentCycleRepresentatives d cycles)
    (capacity : basis.length < r + 2*(k+1)) : SaturatedAtTwo d := by
  intro v w boundary
  let family (i : Fin k) := d (preimages i)
  have dependent : ¬ IntegralIndependent (Fin.cases v family) := by
    intro h
    have doubled := integralIndependent_double_first h
    have same : (fun i => d (Fin.cases w preimages i)) = Fin.cases (fun t => 2 * v t) family := by
      funext i
      exact Fin.cases boundary (fun _ => rfl) i
    have independent : IntegralIndependent (fun i => d (Fin.cases w preimages i)) := same ▸ doubled
    have bound := boundary_rank_bound basis complete d squareZero mapZero mapAdd mapScale
      (Fin.cases w preimages) independent cycles classes
    omega
  have integral := integralIndependent_of_binaryIndependent family binary
  obtain ⟨a, odd, c, relation⟩ := odd_multiple_into_span v family binary
    (multiple_into_span_of_dependent_extension v family integral dependent)
  let b := a / 2
  have aEq : a = 2*b+1 := by dsimp [b]; omega
  refine ⟨fun t => integralCombination preimages c t + (-b) * w t, ?_⟩
  rw [mapAdd, mapScale, differential_combination d mapZero mapAdd mapScale, boundary]
  change (fun t => integralCombination family c t + (-b) * (2 * v t)) = v
  rw [relation]
  funext t
  rw [aEq]
  grind

end Jones.Khovanov.IntegralRank

namespace Jones.Khovanov.UnreducedCube

variable {n : Nat} {word : BraidWord n}

theorem integral_cycle_lift_of_saturated (saturated : IntegralRank.SaturatedAtTwo (signedDifferential (word := word)))
    (v : Pivot.Vector (State word)) (closed : (complex word).d v = Pivot.zero) :
    ∃ z, signedDifferential z = (fun _ => 0) ∧ modTwo z = v :=
  saturated.lift_cycle signedDifferential_add signedDifferential_scale (complex word) modTwo_signedDifferential v closed

end Jones.Khovanov.UnreducedCube

namespace Jones.Khovanov.ReducedScalars

variable {n : Nat} {word : BraidWord n}

theorem integral_cycle_lift_of_saturated (saturated : IntegralRank.SaturatedAtTwo (signedDifferential (word := word)))
    (v : Pivot.Vector (State word)) (closed : (LinearizedCube.complex word).d v = Pivot.zero) :
    ∃ z, signedDifferential z = (fun _ => 0) ∧ modTwo z = v :=
  saturated.lift_cycle signedDifferential_add signedDifferential_scale (LinearizedCube.complex word)
    modTwo_signedDifferential v closed

end Jones.Khovanov.ReducedScalars

namespace Jones.Khovanov.Reduction

open IntegralRank

private theorem unreduced_pivot_lifts (b : Braid) :
    let k := (reduce (ofBraid b)).pivots
    ∃ preimages : Fin (k+k) → UnreducedCube.State b.word → Int,
      BinaryIndependent (fun i => UnreducedCube.modTwo (UnreducedCube.signedDifferential (preimages i))) := by
  obtain ⟨p, independent⟩ := independent_boundaries_of_reduce (ofBraid b)
  obtain ⟨q, doubled⟩ := UnreducedCube.independent_doubled_boundaries p independent
  refine ⟨fun i => UnreducedCube.binaryLift (q i), ?_⟩
  simpa only [UnreducedCube.modTwo_signedDifferential, UnreducedCube.modTwo_binaryLift] using doubled

private theorem unreduced_pivot_count (b : Braid) :
    let k := (reduce (ofBraid b)).pivots
    (UnreducedCube.states b.word).length = 2 * (homologyDegrees b).length + 2 * (k+k) := by
  have size := (reduce (ofBraid b)).basisSize
  have terminal : (reduce (ofBraid b)).terminal.nodes.length = (homologyDegrees b).length := by
    simp [homologyDegrees, braidNormalForm, FiniteComplex.degreeTable]
  have original : (ofBraid b).nodes.length = (ConcreteCube.states b.word).length := rfl
  rw [terminal, original] at size
  dsimp only
  rw [UnreducedCube.states_length]
  omega

/-- The unreduced rational rank is at most twice the reduced mod-two rank. -/
theorem unreduced_rational_rank_le_modTwo (b : Braid) {r : Nat}
    (cycles : Fin r → UnreducedCube.State b.word → Rat)
    (classes : UnreducedCube.IndependentRationalCycles b.word cycles) : r ≤ 2 * (homologyDegrees b).length := by
  obtain ⟨preimages, independent⟩ := unreduced_pivot_lifts b
  obtain ⟨integral, integralClasses⟩ := UnreducedCube.independentCycles_of_rational cycles classes
  have lifted := integralIndependent_of_binaryIndependent
    (fun i => UnreducedCube.signedDifferential (preimages i)) independent
  have bound := UnreducedCube.boundary_rank_bound_of_independent_cycles preimages lifted integral integralClasses
  rw [unreduced_pivot_count b] at bound
  omega

/-- If the rational unreduced rank reaches twice the reduced mod-two
rank, the actual integral unreduced homology has no 2-primary torsion. -/
theorem unreduced_saturated_at_two_of_rational_rank (b : Braid) {r : Nat}
    (cycles : Fin r → UnreducedCube.State b.word → Rat)
    (classes : UnreducedCube.IndependentRationalCycles b.word cycles)
    (large : 2 * (homologyDegrees b).length ≤ r) : SaturatedAtTwo (UnreducedCube.signedDifferential (word := b.word)) := by
  obtain ⟨preimages, independent⟩ := unreduced_pivot_lifts b
  obtain ⟨integral, integralClasses⟩ := UnreducedCube.independentCycles_of_rational cycles classes
  refine boundary_saturated_at_two (UnreducedCube.states b.word) UnreducedCube.mem_states
    UnreducedCube.signedDifferential UnreducedCube.signedDifferential_square
    (UnreducedCube.signedDifferential_zero b.word) UnreducedCube.signedDifferential_add
    UnreducedCube.signedDifferential_scale preimages independent integral integralClasses ?_
  rw [unreduced_pivot_count b]
  omega

/-- Equality of reduced rational and mod-two ranks also excludes
2-primary torsion from the actual reduced integral complex. -/
theorem reduced_saturated_at_two_of_rational_rank (b : Braid) {r : Nat}
    (cycles : Fin r → ConcreteCube.State b.word → Rat)
    (classes : ReducedScalars.IndependentRationalCycles b.word cycles)
    (large : (homologyDegrees b).length ≤ r) : SaturatedAtTwo (ReducedScalars.signedDifferential (word := b.word)) := by
  obtain ⟨p, independent⟩ := independent_boundaries_of_reduce (ofBraid b)
  let preimages i := ReducedScalars.binaryLift (p i)
  have reduction : (fun i t => UnreducedCube.parity (ReducedScalars.signedDifferential (preimages i) t)) =
      fun i => (LinearizedCube.complex b.word).d (p i) := by
    funext i
    change ReducedScalars.modTwo (ReducedScalars.signedDifferential (ReducedScalars.binaryLift (p i))) = _
    rw [ReducedScalars.modTwo_signedDifferential]
    exact congrArg (LinearizedCube.complex b.word).d (ReducedScalars.modTwo_binaryLift (p i))
  obtain ⟨integral, integralClasses⟩ := independentCycles_of_rational (ConcreteCube.states b.word)
    ConcreteCube.mem_states ReducedScalars.signedDifferential ReducedScalars.rationalDifferential
    ReducedScalars.rationalize_signedDifferential ReducedScalars.rationalDifferential_scale cycles classes
  refine boundary_saturated_at_two (ConcreteCube.states b.word) ConcreteCube.mem_states
    ReducedScalars.signedDifferential ReducedScalars.signedDifferential_square
    (ReducedScalars.signedDifferential_zero b.word) ReducedScalars.signedDifferential_add
    ReducedScalars.signedDifferential_scale preimages (by rwa [reduction]) integral integralClasses ?_
  have size := (reduce (ofBraid b)).basisSize
  have terminal : (reduce (ofBraid b)).terminal.nodes.length = (homologyDegrees b).length := by
    simp [homologyDegrees, braidNormalForm, FiniteComplex.degreeTable]
  have original : (ofBraid b).nodes.length = (ConcreteCube.states b.word).length := rfl
  rw [terminal, original] at size
  omega

end Jones.Khovanov.Reduction
