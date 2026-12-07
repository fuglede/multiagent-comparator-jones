import Proofs.KhovanovRationalDecomposedHomology
import Proofs.BarNatanReducedModel
import Proofs.KhovanovHomologyQuantumParity
import Proofs.KhovanovHomologyScalarComparison

/-! The characteristic-two knot contraction bounds the rational rank
at H = 1. Parity then gives exactly one free polynomial summand. -/

namespace Jones.Khovanov.RationalBarNatan

open RationalFiltration (Linear Cochain add scale zero)
open UnreducedCube (signedReducedCorrection parity_add)
open BarNatanConjugation (monomialComplex monomialCoefficient monomialClass)

variable {n : Nat} {word : BraidWord n}

/-- The signed reduced integral Bar–Natan differential at H = 1. -/
def integralSpecialization (v : ConcreteCube.State word → Int) : ConcreteCube.State word → Int :=
  fun t => ReducedScalars.signedDifferential v t + signedReducedCorrection v t

def rationalize (v : ConcreteCube.State word → Int) : Cochain (ConcreteCube.State word) :=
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

theorem rationalize_integralSpecialization (v : ConcreteCube.State word → Int) :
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

theorem integralSpecialization_zero :
    integralSpecialization (fun _ : ConcreteCube.State word => 0) = fun _ => 0 := by
  apply rationalize_injective
  rw [rationalize_integralSpecialization, rationalize_zero, Linear.map_zero]

theorem integralSpecialization_square (v : ConcreteCube.State word → Int) :
    integralSpecialization (integralSpecialization v) = fun _ => 0 := by
  apply rationalize_injective
  rw [rationalize_integralSpecialization, rationalize_integralSpecialization, rationalize_zero]
  exact specializedDifferential_square _

theorem integralSpecialization_add (u v : ConcreteCube.State word → Int) :
    integralSpecialization (fun t => u t + v t) = fun t => integralSpecialization u t + integralSpecialization v t := by
  apply rationalize_injective
  rw [rationalize_integralSpecialization, rationalize_add, rationalize_add,
    rationalize_integralSpecialization, rationalize_integralSpecialization, Linear.map_add]

theorem integralSpecialization_scale (a : Int) (v : ConcreteCube.State word → Int) :
    integralSpecialization (fun t => a * v t) = fun t => a * integralSpecialization v t := by
  apply rationalize_injective
  rw [rationalize_integralSpecialization, rationalize_scale, rationalize_scale,
    rationalize_integralSpecialization, Linear.map_scale]

theorem modTwo_integralSpecialization (v : ConcreteCube.State word → Int) :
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
    r ≤ 1 ∧ (ConcreteCube.states b.word).length % 2 = 1 ∧
      (0 < r → IntegralRank.SaturatedAtTwo (integralSpecialization (word := b.word))) := by
  let c := modTwoSpecialization b
  obtain ⟨preimages, independent⟩ := IntegralRank.independent_boundaries_of_reduce c
  let lifts (i : Fin (Reduction.reduce c).pivots) := ReducedScalars.binaryLift (preimages i)
  have family : (fun i => ReducedScalars.modTwo (integralSpecialization (lifts i))) =
      (fun i => c.differential.d (preimages i)) := by
    funext i
    rw [modTwo_integralSpecialization, show ReducedScalars.modTwo (lifts i) = preimages i from
      ReducedScalars.modTwo_binaryLift (preimages i)]
  have binaryIndependent : IntegralRank.BinaryIndependent (fun i => ReducedScalars.modTwo (integralSpecialization (lifts i))) :=
    by rwa [family]
  have liftIndependent : IntegralRank.IntegralIndependent (fun i => integralSpecialization (lifts i)) :=
    IntegralRank.integralIndependent_of_binaryIndependent _ binaryIndependent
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
  refine ⟨by omega, by omega, fun nonzero => ?_⟩
  exact IntegralRank.boundary_saturated_at_two (ConcreteCube.states b.word) ConcreteCube.mem_states
    integralSpecialization integralSpecialization_square integralSpecialization_zero
    integralSpecialization_add integralSpecialization_scale lifts binaryIndependent integral integralClasses (by omega)

private theorem independent_single_binary_cycle {α : Type} {d : Pivot.Complex α} (z : d.Cycle)
    (nonzero : (Quotient.mk _ z : d.Homology) ≠ d.zeroClass) :
    IntegralRank.IndependentBinaryCycles d (fun _ : Fin 1 => z.val) := by
  refine ⟨fun _ => z.property, fun c w relation => ?_⟩
  have combination (t : α) : IntegralRank.binaryCombination (fun _ : Fin 1 => z.val) c t = (c 0 && z.val t) := by
    change Linearization.sum (List.finRange 1) (fun i => c i && z.val t) = _
    rw [show (List.finRange 1) = [0] from rfl, Linearization.sum_cons]
    simp [Linearization.sum]
  by_cases active : c 0 = true
  · have boundary : d.d w = z.val := by
      funext t
      rw [relation, combination, active, Bool.true_and]
    apply (nonzero ?_).elim
    apply Quotient.sound
    exact ⟨w, by simpa [Pivot.Complex.zeroClass, Pivot.add_zero] using boundary⟩
  · funext i
    have same : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [same]
    exact Bool.eq_false_iff.mpr active

private theorem specialized_has_degree_zero (b : Braid) (knot : IsKnot b)
    (saturation : IntegralRank.SaturatedAtTwo (integralSpecialization (word := b.word))) :
    let C := ofLinear (specializedDifferential b.word) specializedDifferential_square
    ∃ z : C.Cycle, C.SupportedIn (fun s => (s.bidegree.1, 0)) (0,0) z.val ∧ C.classOf z ≠ C.zeroClass := by
  let C := ofLinear (specializedDifferential b.word) specializedDifferential_square
  let M := monomialComplex b.word
  obtain ⟨binary, supported, classEq⟩ := BarNatanConjugation.monomialClass_in_degree_zero b knot true
  have binaryNonzero : (Quotient.mk _ binary : M.Homology) ≠ M.zeroClass := by
    rw [classEq]
    exact BarNatanConjugation.monomialClass_nonzero b
  obtain ⟨int, closed, reduction⟩ := saturation.lift_cycle integralSpecialization_add
    integralSpecialization_scale M modTwo_integralSpecialization binary.val binary.property
  let intZero (s : ConcreteCube.State b.word) : Int := if s.bidegree.1 = 0 then int s else 0
  have project :
      rationalize intZero = RationalFiltration.weightProjection
        (fun s : ConcreteCube.State b.word => s.bidegree.1) 0 (rationalize int) := by
    funext t
    by_cases same : t.bidegree.1 = 0 <;> simp [rationalize, intZero, RationalFiltration.weightProjection, same]
  have rationalClosed : specializedDifferential b.word (rationalize intZero) = zero := by
    rw [project, Linear.map_weightProjection specializedDifferential_graded, ← rationalize_integralSpecialization,
      closed, rationalize_zero]
    funext t
    simp [RationalFiltration.weightProjection, zero]
  have intClosed : integralSpecialization intZero = fun _ => 0 :=
    rationalize_injective ((rationalize_integralSpecialization intZero).trans (rationalClosed.trans rationalize_zero.symm))
  have binaryRead : ReducedScalars.modTwo intZero = binary.val := by
    funext t
    by_cases same : t.bidegree.1 = 0
    · change UnreducedCube.parity (if t.bidegree.1 = 0 then int t else 0) = binary.val t
      rw [ite_eq_left same]
      exact congrFun reduction t
    · rw [supported t same]
      change UnreducedCube.parity (if t.bidegree.1 = 0 then int t else 0) = false
      rw [ite_eq_right same]
      rfl
  have binaryIndependent := independent_single_binary_cycle binary binaryNonzero
  have lifted : IntegralRank.IndependentCycleRepresentatives integralSpecialization (fun _ : Fin 1 => intZero) :=
    saturation.independentCycles_of_modTwo M modTwo_integralSpecialization _ (fun _ => intClosed)
      (by change IntegralRank.IndependentBinaryCycles M (fun _ : Fin 1 => ReducedScalars.modTwo intZero)
          rwa [binaryRead])
  have independent := lifted.rationalize (ConcreteCube.states b.word) ConcreteCube.mem_states
    (specializedDifferential b.word) rationalize_integralSpecialization
  let cycle : C.Cycle := ⟨rationalize intZero, rationalClosed⟩
  refine ⟨cycle, ?_, ?_⟩
  · intro t away
    have different : t.bidegree.1 ≠ 0 := fun h => away (Prod.ext h rfl)
    change ((if t.bidegree.1 = 0 then int t else 0 : Int) : Rat) = 0
    rw [ite_eq_right different, Rat.intCast_zero]
  · intro vanishes
    obtain ⟨w, boundary⟩ := (C.classOf_eq_zero_iff cycle).mp vanishes
    have relation : specializedDifferential b.word w =
        IntegralRank.rationalCombination (fun _ : Fin 1 => rationalize intZero) (fun _ => 1) := by
      funext t
      change C.d w t = _
      rw [boundary]
      change rationalize intZero t = ((List.finRange 1).map (fun _ => 1 * rationalize intZero t)).sum
      rw [show List.finRange 1 = [0] from rfl]
      simp [Rat.one_mul, Rat.add_zero]
    have impossible := congrFun (independent.2 (fun _ => 1) w relation) (0 : Fin 1)
    exact (by decide : (1 : Rat) ≠ 0) impossible

/-- The signed rational Bar–Natan complex at H = 1. -/
abbrev specializedComplex (word : BraidWord n) :=
  ofLinear (specializedDifferential word) specializedDifferential_square

private theorem specialized_rank_and_saturation (b : Braid) (knot : IsKnot b) :
    (specializedComplex b.word).HasRank 1 ∧
      IntegralRank.SaturatedAtTwo (integralSpecialization (word := b.word)) := by
  obtain ⟨r,_,_,grades,_,_,⟨basis⟩,_,_,_,⟨cycles,classes⟩,_⟩ :=
    exists_polynomialHomologyCoordinates_with_filtration b.word
  obtain ⟨small, odd, saturation⟩ := specializedRank_bound b knot cycles classes
  have one : r = 1 := by omega
  have length : (grades.free.map (fun q => (q.1, (0 : Int)))).length = 1 := by
    rw [List.length_map, grades.free_length, one]
  exact ⟨length ▸ basis.hasRank, saturation (by omega)⟩

theorem specialized_hasRank_one (b : Braid) (knot : IsKnot b) : (specializedComplex b.word).HasRank 1 :=
  (specialized_rank_and_saturation b knot).1

/-- At H = 1 the full integral reduced knot complex has no homology of order two. -/
theorem integralSpecialization_saturatedAtTwo (b : Braid) (knot : IsKnot b) :
    IntegralRank.SaturatedAtTwo (integralSpecialization (word := b.word)) :=
  (specialized_rank_and_saturation b knot).2

/-- Some nonzero rational class at H = 1 is represented at or above
the specified quantum degree. For knots the homology is one-dimensional. -/
def rationalCanonicalClassAbove (b : Braid) (p : Int) : Prop :=
  (specializedComplex b.word).HasNonzeroClassAbove (fun s => s.bidegree.2) p

/-- The single free generator determines the filtration of nonzero
classes in the specialization at H = 1. -/
theorem exists_cyclicHomologyComparison_with_filtration (b : Braid) (knot : IsKnot b) :
    ∃ (m : Nat) (powers : Fin m → Nat) (grades : RationalFiltration.PolynomialPivotDegrees 1 powers),
      (∀ q, rankEulerCoefficient grades.table q = reducedChainEulerCoefficient b q) ∧
      Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex b.word) ConcreteCube.State.bidegree grades.table) ∧
      (∃ q, grades.free = [(0,q)] ∧ ∀ p, rationalCanonicalClassAbove b p ↔ p ≤ q) ∧
      (∀ i, 0 < powers i) ∧ Nonempty (CyclicHomologyComparison b.word powers) := by
  obtain ⟨r,m,powers,grades,euler,⟨basis⟩,⟨underlyingBasis⟩,filtration,positive,parity,⟨cycles,classes⟩,⟨coordinates⟩⟩ :=
    exists_polynomialHomologyCoordinates_with_filtration b.word
  obtain ⟨small, odd, saturation⟩ := specializedRank_bound b knot cycles classes
  have one : r = 1 := by omega
  subst r
  have degree : (fun s : ConcreteCube.State b.word => (s.bidegree.1, 2 * sliceWeight s)) =
      ConcreteCube.State.bidegree := by
    funext s
    refine Prod.ext rfl ?_
    change 2 * (s.bidegree.2 / 2) = s.bidegree.2
    have := Reduction.state_quantum_even b knot s
    omega
  have free : ∃ q, grades.free = [(0,q)] := by
    obtain ⟨⟨h,q⟩, single⟩ := List.length_eq_one_iff.mp grades.free_length
    have member := (underlyingBasis.mem_table_iff (0,0)).mpr (specialized_has_degree_zero b knot (saturation (by decide)))
    rw [single] at member
    have atZero : (0 : Int) = h := by simpa using member
    exact ⟨q, by rwa [atZero]⟩
  obtain ⟨q,single⟩ := free
  let reducedBasis := basis.changeDegree degree
  have qInTable : (0,q) ∈ grades.table := by
    exact List.mem_append_left _ (single ▸ List.mem_cons_self (a := (0,q)))
  have even : q % 2 = 0 := by
    obtain ⟨z,support,nonzero⟩ := (reducedBasis.mem_table_iff (0,q)).mp qInTable
    apply Classical.byContradiction
    intro odd
    apply nonzero
    have zeroVector : z.val = (reducedComplex b.word).zero := by
      funext t
      apply support t
      intro same
      have qEq : t.bidegree.2 = q := congrArg Prod.snd same
      exact odd (qEq ▸ Reduction.state_quantum_even b knot t)
    exact ((reducedComplex b.word).classOf_eq_zero_iff z).mpr
      ⟨(reducedComplex b.word).zero, (reducedComplex b.word).d_zero.trans zeroVector.symm⟩
  refine ⟨m,powers,grades,?_,⟨reducedBasis⟩,⟨q,single,?_⟩,positive,⟨cyclicHomologyComparison_of_one_free coordinates⟩⟩
  · intro j
    rw [← euler, degree, ConcreteCube.states_euler]
  · intro p
    have atWeight : rationalCanonicalClassAbove b p ↔
        (specializedComplex b.word).HasNonzeroClassAbove sliceWeight ((p + 1) / 2) := by
      have weights (t : ConcreteCube.State b.word) : 2 * sliceWeight t = t.bidegree.2 :=
        congrArg Prod.snd (congrFun degree t)
      constructor
      · rintro ⟨z,support,nonzero⟩
        refine ⟨z, fun t below => support t ?_, nonzero⟩
        change sliceWeight t < (p + 1) / 2 at below
        change t.bidegree.2 < p
        have := weights t
        omega
      · rintro ⟨z,support,nonzero⟩
        refine ⟨z, fun t below => support t ?_, nonzero⟩
        change t.bidegree.2 < p at below
        change sliceWeight t < (p + 1) / 2
        have := weights t
        omega
    rw [atWeight, filtration, single]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
    omega

private theorem exists_rationalCanonicalLevel (b : Braid) (knot : IsKnot b) :
    ∃ q, ∀ p, rationalCanonicalClassAbove b p ↔ p ≤ q := by
  obtain ⟨_,_,_,_,_,⟨q,_,threshold⟩,_,_⟩ :=
    exists_cyclicHomologyComparison_with_filtration b knot
  exact ⟨q,threshold⟩

/-- The largest quantum filtration level carrying a nonzero class of the
rational reduced complex specialized at H = 1. -/
noncomputable def rationalCanonicalLevel (b : Braid) (knot : IsKnot b) : Int :=
  Classical.choose (exists_rationalCanonicalLevel b knot)

theorem rationalCanonicalClassAbove_iff (b : Braid) (knot : IsKnot b) (p : Int) :
    rationalCanonicalClassAbove b p ↔ p ≤ rationalCanonicalLevel b knot :=
  Classical.choose_spec (exists_rationalCanonicalLevel b knot) p

theorem rationalCanonicalLevel_eq_of_threshold (b : Braid) (knot : IsKnot b) (q : Int)
    (threshold : ∀ p, rationalCanonicalClassAbove b p ↔ p ≤ q) :
    rationalCanonicalLevel b knot = q := by
  apply Int.le_antisymm
  · exact (threshold _).mp ((rationalCanonicalClassAbove_iff b knot _).mpr (Int.le_refl _))
  · exact (rationalCanonicalClassAbove_iff b knot _).mp ((threshold _).mpr (Int.le_refl _))

/-- The filtration level is realized in the ordinary reduced rational
homology in homological degree zero. -/
theorem reduced_has_rationalCanonicalLevel (b : Braid) (knot : IsKnot b) :
    (reducedComplex b.word).HasNonzeroClassInDegree ConcreteCube.State.bidegree
      (0, rationalCanonicalLevel b knot) := by
  obtain ⟨_,_,grades,_,⟨basis⟩,⟨q,single,threshold⟩,_,_⟩ :=
    exists_cyclicHomologyComparison_with_filtration b knot
  rw [rationalCanonicalLevel_eq_of_threshold b knot q threshold]
  exact (basis.mem_table_iff (0,q)).mp
    (List.mem_append_left _ (single ▸ List.mem_cons_self (a := (0,q))))

theorem exists_state_at_rationalCanonicalLevel (b : Braid) (knot : IsKnot b) :
    ∃ t : ConcreteCube.State b.word, t.bidegree = (0, rationalCanonicalLevel b knot) := by
  obtain ⟨z,support,nonzero⟩ := reduced_has_rationalCanonicalLevel b knot
  apply Classical.byContradiction
  intro missing
  apply nonzero
  have zeroVector : z.val = (reducedComplex b.word).zero := by
    funext t
    exact support t (fun equal => missing ⟨t,equal⟩)
  exact ((reducedComplex b.word).classOf_eq_zero_iff z).mpr
    ⟨(reducedComplex b.word).zero, (reducedComplex b.word).d_zero.trans zeroVector.symm⟩

/-- The cyclic model and the ordinary homogeneous reduced basis for a
knot, with degrees read from the same filtered pivot decomposition. -/
theorem exists_cyclicHomologyComparison_with_basis (b : Braid) (knot : IsKnot b) :
    ∃ (m : Nat) (powers : Fin m → Nat) (grades : RationalFiltration.PolynomialPivotDegrees 1 powers),
      (∀ q, rankEulerCoefficient grades.table q = reducedChainEulerCoefficient b q) ∧
      Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex b.word) ConcreteCube.State.bidegree grades.table) ∧
      (∃ q, grades.free = [(0,q)]) ∧
      (∀ i, 0 < powers i) ∧ Nonempty (CyclicHomologyComparison b.word powers) := by
  obtain ⟨m,powers,grades,euler,basis,⟨q,single,_⟩,positive,comparison⟩ :=
    exists_cyclicHomologyComparison_with_filtration b knot
  exact ⟨m,powers,grades,euler,basis,⟨q,single⟩,positive,comparison⟩

/-- For a knot the cyclic model has one free summand. The recorded
pivot degrees give the ordinary signed Euler coefficients in the
original quantum grading. -/
theorem exists_cyclicHomologyComparison_with_grading (b : Braid) (knot : IsKnot b) :
    ∃ (m : Nat) (powers : Fin m → Nat) (grades : RationalFiltration.PolynomialPivotDegrees 1 powers),
      (∀ q, rankEulerCoefficient grades.table q = reducedChainEulerCoefficient b q) ∧
      (∀ i, 0 < powers i) ∧ Nonempty (CyclicHomologyComparison b.word powers) := by
  obtain ⟨m,powers,grades,euler,_,_,positive,comparison⟩ := exists_cyclicHomologyComparison_with_basis b knot
  exact ⟨m,powers,grades,euler,positive,comparison⟩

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

/-- If the rational homological parity is fixed at every quantum
degree, a unit Jones polynomial forces concrete rational rank one. -/
theorem reduced_rank_one_of_unit_of_parityPure (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (pure : ∀ a, (reducedComplex b.word).HasNonzeroClassInDegree ConcreteCube.State.bidegree a →
      ∀ c, (reducedComplex b.word).HasNonzeroClassInDegree ConcreteCube.State.bidegree c →
        a.2 = c.2 → a.1 % 2 = c.1 % 2) : (reducedComplex b.word).HasRank 1 := by
  obtain ⟨_,_,grades,euler,⟨basis⟩,_,_,_⟩ := exists_cyclicHomologyComparison_with_basis b knot
  have pureTable : QuantumParityPure grades.table := by
    intro a ha c hc same
    exact pure a ((basis.mem_table_iff a).mp ha) c ((basis.mem_table_iff c).mp hc) same
  have unitEuler : rankEulerCoefficient grades.table = oneCoefficient :=
    (funext euler).trans ((jonesCoefficient_eq_one_iff b).mp unit)
  exact (length_eq_one_of_parityPure_unit pureTable unitEuler) ▸ basis.hasRank


end Jones.Khovanov.RationalBarNatan
