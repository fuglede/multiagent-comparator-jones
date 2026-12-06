import Proofs.KhovanovRationalDecomposedHomology
import Proofs.BarNatanReducedModel
import Proofs.KhovanovHomologyQuantumParity

/-! The characteristic-two knot contraction bounds the rational rank
at H = 1. Parity then gives exactly one free polynomial summand. -/

namespace Jones.Khovanov.RationalBarNatan

open RationalFiltration (Linear Cochain add scale zero)
open UnreducedCube (signedReducedCorrection parity_add)
open BarNatanConjugation (monomialComplex monomialCoefficient monomialClass)

variable {n : Nat} {word : BraidWord n}

private def integralSpecialization (v : ConcreteCube.State word → Int) : ConcreteCube.State word → Int :=
  fun t => ReducedScalars.signedDifferential v t + signedReducedCorrection v t

private def rationalize (v : ConcreteCube.State word → Int) : Cochain (ConcreteCube.State word) :=
  fun t => (v t : Rat)

private theorem rationalize_injective : Function.Injective (rationalize (word := word)) := by
  intro u v same
  funext t
  exact Rat.intCast_inj.mp (congrFun same t)

private theorem rationalize_zero : rationalize (fun _ : ConcreteCube.State word => 0) = zero := by
  funext t
  exact Rat.intCast_zero

private theorem rationalize_add (u v : ConcreteCube.State word → Int) :
    rationalize (fun t => u t + v t) = add (rationalize u) (rationalize v) :=
  funext (fun t => Rat.intCast_add (u t) (v t))

private theorem rationalize_scale (a : Int) (v : ConcreteCube.State word → Int) :
    rationalize (fun t => a * v t) = scale (a : Rat) (rationalize v) :=
  funext (fun t => Rat.intCast_mul a (v t))

private theorem rationalize_integralSpecialization (v : ConcreteCube.State word → Int) :
    rationalize (integralSpecialization v) = specializedDifferential word (rationalize v) := by
  unfold integralSpecialization
  rw [rationalize_add]
  funext t
  change (ReducedScalars.signedDifferential v t : Rat) + (signedReducedCorrection v t : Rat) =
    ReducedScalars.rationalDifferential (rationalize v) t +
      UnreducedCube.rationalReducedCorrection word (rationalize v) t
  exact (congrArg (fun x : Rat => x + (signedReducedCorrection v t : Rat))
    (congrFun (ReducedScalars.rationalize_signedDifferential v) t)).trans
    (congrArg (fun x : Rat => ReducedScalars.rationalDifferential (rationalize v) t + x)
      (congrFun (UnreducedCube.rationalize_signedReducedCorrection v) t))

private theorem integralSpecialization_zero :
    integralSpecialization (fun _ : ConcreteCube.State word => 0) = fun _ => 0 := by
  apply rationalize_injective
  rw [rationalize_integralSpecialization, rationalize_zero, Linear.map_zero]

private theorem integralSpecialization_square (v : ConcreteCube.State word → Int) :
    integralSpecialization (integralSpecialization v) = fun _ => 0 := by
  apply rationalize_injective
  rw [rationalize_integralSpecialization, rationalize_integralSpecialization, rationalize_zero]
  exact specializedDifferential_square _

private theorem integralSpecialization_add (u v : ConcreteCube.State word → Int) :
    integralSpecialization (fun t => u t + v t) = fun t => integralSpecialization u t + integralSpecialization v t := by
  apply rationalize_injective
  rw [rationalize_integralSpecialization, rationalize_add, rationalize_add,
    rationalize_integralSpecialization, rationalize_integralSpecialization, Linear.map_add]

private theorem integralSpecialization_scale (a : Int) (v : ConcreteCube.State word → Int) :
    integralSpecialization (fun t => a * v t) = fun t => a * integralSpecialization v t := by
  apply rationalize_injective
  rw [rationalize_integralSpecialization, rationalize_scale, rationalize_scale,
    rationalize_integralSpecialization, Linear.map_scale]

private theorem modTwo_integralSpecialization (v : ConcreteCube.State word → Int) :
    ReducedScalars.modTwo (integralSpecialization v) = (monomialComplex word).d (ReducedScalars.modTwo v) := by
  have split : ReducedScalars.modTwo (integralSpecialization v) =
      Pivot.add (ReducedScalars.modTwo (ReducedScalars.signedDifferential v))
        (ReducedScalars.modTwo (signedReducedCorrection v)) :=
    funext (fun t => parity_add (ReducedScalars.signedDifferential v t) (signedReducedCorrection v t))
  rw [split, ReducedScalars.modTwo_signedDifferential, UnreducedCube.modTwo_signedReducedCorrection]
  exact (BarNatanConcreteSaddles.extendWith_deformed (ReducedScalars.modTwo v)).symm

/-- At H = 1 keep the homological degree and use constant quantum
degree for the ordinary matrix reduction of the deformed differential. -/
private abbrev modTwoSpecialization (b : Braid) : Reduction.FiniteComplex where
  Index := ConcreteCube.State b.word
  indexDecEq := inferInstance
  nodes := ConcreteCube.states b.word
  complete := ConcreteCube.mem_states
  nodup := ConcreteCube.states_nodup b.word
  differential := monomialComplex b.word
  degree s := (s.bidegree.1, 0)
  shift := by
    intro q v supported
    by_cases qZero : q.2 = 0
    · have h : Pivot.supportedIn (fun s : ConcreteCube.State b.word => s.bidegree.1) q.1 v := by
        intro s away
        apply supported s
        intro same
        have first := congrArg Prod.fst same
        exact away first
      intro t away
      exact Reduction.monomial_raises_homological b h t
        (fun same => away (Prod.ext same qZero.symm))
    · have z : v = Pivot.zero := by
        funext s
        exact supported s (fun same => qZero (congrArg Prod.snd same).symm)
      rw [z, Pivot.Complex.map_zero]
      exact fun _ _ => rfl
  columns := Reduction.FiniteComplex.cache (ConcreteCube.states b.word) (fun s => (monomialComplex b.word).d (Pivot.basis s))
  columns_correct := Reduction.FiniteComplex.cache_correct _ _ ConcreteCube.mem_states

private theorem modTwoSpecialization_terminalLength (b : Braid) (knot : IsKnot b) :
    (Reduction.reduce (modTwoSpecialization b)).terminal.nodes.length = 1 := by
  let c := modTwoSpecialization b
  let normal := Reduction.reduce c
  let code (v : Pivot.Vector normal.terminal.Index) := monomialCoefficient b (normal.classOfCoordinates v)
  have read (x : Bool) : code (normal.homologyCoordinates (monomialClass b x)) = x := by
    unfold code
    rw [normal.classOfCoordinates_homologyCoordinates, BarNatanConjugation.monomialCoefficient_class]
  have injective : Function.Injective code := by
    intro u v same
    have lifts := congrArg (monomialClass b) same
    change monomialClass b (monomialCoefficient b (normal.classOfCoordinates u)) =
      monomialClass b (monomialCoefficient b (normal.classOfCoordinates v)) at lifts
    rw [BarNatanConjugation.monomialClass_coefficient b knot,
      BarNatanConjugation.monomialClass_coefficient b knot] at lifts
    simpa only [normal.homologyCoordinates_classOfCoordinates] using congrArg normal.homologyCoordinates lifts
  have distinctFromZero (s : normal.terminal.Index) : code (Pivot.basis s) ≠ code Pivot.zero := by
    intro same
    have atS := congrFun (injective same) s
    simp [Pivot.basis, Pivot.zero] at atS
  have onlyOne (s t : normal.terminal.Index) : s = t := by
    have equalCode : code (Pivot.basis s) = code (Pivot.basis t) := by
      have hs := distinctFromZero s
      have ht := distinctFromZero t
      generalize code (Pivot.basis s) = a at hs ⊢
      generalize code (Pivot.basis t) = b at ht ⊢
      generalize code Pivot.zero = c at hs ht
      cases a <;> cases b <;> cases c <;> simp_all
    have atS := congrFun (injective equalCode) s
    simpa [Pivot.basis, eq_comm] using atS.symm
  have nd := normal.terminal.nodup
  have complete := normal.terminal.complete
  change normal.terminal.nodes.length = 1
  cases nodes : normal.terminal.nodes with
  | nil =>
    have impossible (s : normal.terminal.Index) : False := by simpa [nodes] using complete s
    have same : normal.homologyCoordinates (monomialClass b false) = normal.homologyCoordinates (monomialClass b true) :=
      funext (fun s => (impossible s).elim)
    have different := congrArg code same
    rw [read, read] at different
    contradiction
  | cons s rest =>
    cases rest with
    | nil => rfl
    | cons t rest =>
      have ne : s ≠ t := by
        have h := List.nodup_cons.mp (nodes ▸ nd)
        exact fun same => h.1 (same ▸ List.mem_cons_self)
      exact (ne (onlyOne s t)).elim

private theorem specializedRank_bound (b : Braid) (knot : IsKnot b) {r : Nat}
    (cycles : Fin r → Cochain (ConcreteCube.State b.word))
    (classes : IntegralRank.IndependentRationalCycles (specializedDifferential b.word).map cycles) :
    r ≤ 1 ∧ (ConcreteCube.states b.word).length % 2 = 1 := by
  let c := modTwoSpecialization b
  obtain ⟨preimages, independent⟩ := IntegralRank.independent_boundaries_of_reduce c
  let lifts (i : Fin (Reduction.reduce c).pivots) := ReducedScalars.binaryLift (preimages i)
  have family : (fun i => ReducedScalars.modTwo (integralSpecialization (lifts i))) =
      (fun i => c.differential.d (preimages i)) := by
    funext i
    rw [modTwo_integralSpecialization, show ReducedScalars.modTwo (lifts i) = preimages i from
      ReducedScalars.modTwo_binaryLift (preimages i)]
  have liftIndependent : IntegralRank.IntegralIndependent (fun i => integralSpecialization (lifts i)) :=
    IntegralRank.integralIndependent_of_binaryIndependent _ (by
      change IntegralRank.BinaryIndependent (fun i => ReducedScalars.modTwo (integralSpecialization (lifts i)))
      rwa [family])
  obtain ⟨integral, integralClasses⟩ := IntegralRank.independentCycles_of_rational
    (ConcreteCube.states b.word) ConcreteCube.mem_states integralSpecialization (specializedDifferential b.word).map
    rationalize_integralSpecialization (specializedDifferential b.word).map_scale cycles classes
  have bound := IntegralRank.boundary_rank_bound (ConcreteCube.states b.word) ConcreteCube.mem_states
    integralSpecialization integralSpecialization_square integralSpecialization_zero
    integralSpecialization_add integralSpecialization_scale lifts liftIndependent integral integralClasses
  have size := (Reduction.reduce c).basisSize
  change (Reduction.reduce (modTwoSpecialization b)).terminal.nodes.length + 2 * (Reduction.reduce c).pivots =
    (ConcreteCube.states b.word).length at size
  rw [modTwoSpecialization_terminalLength b knot] at size
  omega

/-- For a knot the cyclic model has one free summand. The recorded
pivot degrees give the ordinary signed Euler coefficients in the
original quantum grading. -/
theorem exists_cyclicHomologyComparison_with_grading (b : Braid) (knot : IsKnot b) :
    ∃ (m : Nat) (powers : Fin m → Nat) (grades : RationalFiltration.PolynomialPivotDegrees 1 powers),
      (∀ q, rankEulerCoefficient grades.table q = reducedChainEulerCoefficient b q) ∧
      (∀ i, 0 < powers i) ∧ Nonempty (CyclicHomologyComparison b.word powers) := by
  obtain ⟨r,m,powers,grades,euler,positive,parity,⟨cycles,classes⟩,⟨coordinates⟩⟩ :=
    exists_polynomialHomologyCoordinates_with_grading b.word
  obtain ⟨small, odd⟩ := specializedRank_bound b knot cycles classes
  have one : r = 1 := by omega
  subst r
  refine ⟨m,powers,grades,?_,positive,⟨cyclicHomologyComparison_of_one_free coordinates⟩⟩
  intro q
  rw [← euler]
  have quantum : ((ConcreteCube.states b.word).map (fun s => (s.bidegree.1, 2 * sliceWeight s))) =
      (ConcreteCube.states b.word).map ConcreteCube.State.bidegree := by
    apply List.map_congr_left
    intro s _
    refine Prod.ext rfl ?_
    change 2 * (s.bidegree.2 / 2) = s.bidegree.2
    have := Reduction.state_quantum_even b knot s
    omega
  rw [quantum, ConcreteCube.states_euler]

/-- The concrete reduced polynomial homology of a knot has one free
summand and finitely many cyclic summands of positive H-exponent. -/
theorem exists_cyclicHomologyComparison_of_knot (b : Braid) (knot : IsKnot b) :
    ∃ (m : Nat) (powers : Fin m → Nat), (∀ i, 0 < powers i) ∧ Nonempty (CyclicHomologyComparison b.word powers) := by
  obtain ⟨m,powers,_,_,positive,comparison⟩ := exists_cyclicHomologyComparison_with_grading b knot
  exact ⟨m,powers,positive,comparison⟩

/-- The concrete rational reduced and unreduced homology ranks of a
knot are determined by the positive torsion exponents of its
polynomial homology. -/
theorem knotSpecializationCoordinates (b : Braid) (knot : IsKnot b) :
    ∃ (m : Nat) (powers : Fin m → Nat), (∀ i, 0 < powers i) ∧
      Nonempty (RationalHomology.LinearCoordinates (ReducedHomology b.word) (Fin (1 + 2 * m))
        (reducedComplex b.word).combineClasses) ∧
      Nonempty (RationalHomology.LinearCoordinates (UnreducedHomology b.word)
        (Fin (2 + 2 * ((List.ofFn powers).map (min 2)).sum)) (unreducedComplex b.word).combineClasses) := by
  obtain ⟨m, powers, positive, ⟨comparison⟩⟩ := exists_cyclicHomologyComparison_of_knot b knot
  exact ⟨m, powers, positive, comparison.reducedCoordinates_of_positive positive,
    comparison.unreducedCoordinates_count⟩

end Jones.Khovanov.RationalBarNatan
