import Proofs.KhovanovRankFiveBinaryUpperCut

/-! Mod-two representatives control the integral classes killed by two
in the positive exceptional upper cut. -/

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State)
open Reduction (PositiveBinaryUpperBasis)
open BarNatanConjugation (monomialComplex)
open Pivot (Above BoundsAbove supportedIn add scale zero)
open UnreducedCube (parity_add parity_mul eq_twice_of_parity_false)

private theorem modTwo_difference (b : Braid) (v w : State b.word → Int) :
    ReducedScalars.modTwo (fun t => v t - w t) =
      add (ReducedScalars.modTwo v) (ReducedScalars.modTwo w) := by
  funext t
  change UnreducedCube.parity (v t - w t) = (UnreducedCube.parity (v t) ^^ UnreducedCube.parity (w t))
  rw [show v t - w t = v t + (-1) * w t from by omega,
    parity_add,parity_mul,show UnreducedCube.parity (-1) = true by decide,Bool.true_and]

private theorem modTwo_upper_cycle_of_double (b : Braid) (cutoff p : Int) {v u : State b.word → Int}
    (high : integralSupportedAbove cutoff v) (degree : ∀ t, t.bidegree.1 ≠ p → v t = 0)
    (twice : integralSpecialization v = fun t => 2 * u t) :
    Above (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo v) ∧
      supportedIn (fun t => t.bidegree.1) p (ReducedScalars.modTwo v) ∧
      (monomialComplex b.word).d (ReducedScalars.modTwo v) = zero := by
  refine ⟨?_,?_,?_⟩
  · intro t below
    change UnreducedCube.parity (v t) = false
    rw [high t below]
    rfl
  · intro t outside
    change UnreducedCube.parity (v t) = false
    rw [degree t outside]
    rfl
  · rw [← modTwo_integralSpecialization,twice]
    funext t
    change UnreducedCube.parity (2 * u t) = false
    rw [parity_mul]
    rfl

/-- An integral upper vector reduces to a binary boundary exactly
when it is twice an integral vector modulo integral boundaries in the cut. -/
theorem modTwo_bounds_above_iff_divisible_by_two (b : Braid) (knot : IsKnot b) (cutoff : Int)
    {v : State b.word → Int} (high : integralSupportedAbove cutoff v) :
    BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo v) ↔
      ∃ z, integralSupportedAbove cutoff z ∧ IntegralBoundsAbove cutoff (fun t => v t - 2 * z t) := by
  constructor
  · rintro ⟨w,wHigh,wBoundary⟩
    let lift := ReducedScalars.binaryLift w
    have liftHigh : integralSupportedAbove cutoff lift := by
      intro t ht
      simp [lift,ReducedScalars.binaryLift,wHigh t ht]
    have liftBoundary : ReducedScalars.modTwo (integralSpecialization lift) = ReducedScalars.modTwo v := by
      rw [modTwo_integralSpecialization,show lift = ReducedScalars.binaryLift w from rfl,
        ReducedScalars.modTwo_binaryLift]
      exact wBoundary
    let diff (t : State b.word) := v t - integralSpecialization lift t
    have even : ReducedScalars.modTwo diff = zero := by
      rw [show diff = (fun t => v t - integralSpecialization lift t) from rfl,
        modTwo_difference,liftBoundary,Pivot.add_self]
    let half (t : State b.word) := diff t / 2
    have double : diff = fun t => 2 * half t :=
      funext fun t => eq_twice_of_parity_false (congrFun even t)
    refine ⟨half,?_,lift,liftHigh,?_⟩
    · intro t ht
      have off := integral_preserves_quantum b knot cutoff lift liftHigh t ht
      simp [half,diff,high t ht,off]
    · funext t
      have same := congrFun double t
      change v t - integralSpecialization lift t = 2 * half t at same
      omega
  · rintro ⟨z,_,w,wHigh,bounds⟩
    have wHigh₂ : Above (fun t : State b.word => t.bidegree.2) cutoff (ReducedScalars.modTwo w) := by
      intro t below
      change UnreducedCube.parity (w t) = false
      rw [wHigh t below]
      rfl
    refine ⟨ReducedScalars.modTwo w,wHigh₂,?_⟩
    rw [← modTwo_integralSpecialization,bounds,modTwo_difference]
    funext t
    change (UnreducedCube.parity (v t) ^^ UnreducedCube.parity (2 * z t)) = UnreducedCube.parity (v t)
    rw [parity_mul,show UnreducedCube.parity 2 = false by decide,Bool.false_and,Bool.xor_false]

/-- If the binary class of a doubled preimage already bounds in the
upper cut, the original cycle bounds integrally in that cut. -/
theorem integral_bounds_of_binary_preimage (b : Braid) (knot : IsKnot b) (cutoff : Int) {v u : State b.word → Int}
    (high : integralSupportedAbove cutoff v) (twice : integralSpecialization v = fun t => 2 * u t)
    (bounds : BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo v)) :
    IntegralBoundsAbove cutoff u := by
  obtain ⟨z,zHigh,w,_,hw⟩ := (modTwo_bounds_above_iff_divisible_by_two b knot cutoff high).mp bounds
  have square := integralSpecialization_square w
  rw [hw,integralSpecialization_difference,integralSpecialization_scale,twice] at square
  refine ⟨z,zHigh,?_⟩
  funext t
  have eq := congrFun square t
  change 2 * u t - 2 * integralSpecialization z t = 0 at eq
  omega

/-- The cocycle represents a nonzero class killed by two in the
specified homological degree of the integral upper subcomplex. -/
def IntegralUpperOrderTwoInDegree {n : Nat} {word : BraidWord n} (cutoff degree : Int)
    (u : State word → Int) : Prop :=
  integralSupportedAbove cutoff u ∧ (∀ t, t.bidegree.1 ≠ degree → u t = 0) ∧
    integralSpecialization u = (fun _ => 0) ∧
    IntegralBoundsAbove cutoff (fun t => 2 * u t) ∧ ¬ IntegralBoundsAbove cutoff u

/-- Outside degrees one and two, the mod-two upper basis excludes
nonzero classes killed by two. -/
theorem _root_.Jones.Khovanov.Reduction.PositiveBinaryUpperBasis.no_integral_order_two_other_degrees {b : Braid}
    (basis : PositiveBinaryUpperBasis b) (knot : IsKnot b) {degree : Int}
    (otherOne : degree ≠ 1) (otherTwo : degree ≠ 2) {u : State b.word → Int}
    (torsion : IntegralUpperOrderTwoInDegree 2 degree u) : False := by
  obtain ⟨_,uDegree,_,⟨v,vHigh,twice⟩,notBound⟩ := torsion
  obtain ⟨z,zHigh,zDegree,zTwice⟩ := exists_homogeneous_upper_double_preimage
    (p := degree - 1) vHigh (fun t off => uDegree t (by omega)) twice
  obtain ⟨high,graded,closed⟩ := modTwo_upper_cycle_of_double b 2 (degree - 1) zHigh zDegree zTwice
  obtain ⟨a,a',ha,ha',related⟩ := basis.spans high graded closed
  rw [ha (by omega),ha' (by omega),Pivot.scale_false,Pivot.scale_false,Pivot.add_zero,Pivot.add_zero] at related
  exact notBound (integral_bounds_of_binary_preimage b knot 2 zHigh zTwice related)

/-- All nonzero degree-one upper classes killed by two agree. -/
theorem _root_.Jones.Khovanov.Reduction.PositiveBinaryUpperBasis.integral_order_two_degree_one_unique {b : Braid}
    (basis : PositiveBinaryUpperBasis b) (knot : IsKnot b) {u v : State b.word → Int}
    (uTorsion : IntegralUpperOrderTwoInDegree 2 1 u)
    (vTorsion : IntegralUpperOrderTwoInDegree 2 1 v) :
    IntegralBoundsAbove 2 (fun t => u t - v t) := by
  let D := monomialComplex b.word
  have liftClass (x : State b.word → Int) (torsion : IntegralUpperOrderTwoInDegree 2 1 x) :
      ∃ z, integralSupportedAbove 2 z ∧ integralSpecialization z = (fun t => 2 * x t) ∧
        BoundsAbove D (fun t => t.bidegree.2) 2 (add (ReducedScalars.modTwo z) basis.degreeZero.val) := by
    obtain ⟨_,degree,_,⟨w,wHigh,twice⟩,notBound⟩ := torsion
    obtain ⟨z,zHigh,zDegree,zTwice⟩ := exists_homogeneous_upper_double_preimage (p := 0)
      wHigh (fun t off => degree t (by omega)) twice
    obtain ⟨high,graded,closed⟩ := modTwo_upper_cycle_of_double b 2 0 zHigh zDegree zTwice
    obtain ⟨a,a',_,same,related⟩ := basis.spans high graded closed
    rw [same (by decide),Pivot.scale_false,Pivot.add_zero] at related
    cases a with
    | false =>
      rw [Pivot.scale_false,Pivot.add_zero] at related
      exact (notBound (integral_bounds_of_binary_preimage b knot 2 zHigh zTwice related)).elim
    | true =>
      exact ⟨z,zHigh,zTwice,related⟩
  obtain ⟨zu,zuHigh,zuTwice,wu,wuHigh,wuBoundary⟩ := liftClass u uTorsion
  obtain ⟨zv,zvHigh,zvTwice,wv,wvHigh,wvBoundary⟩ := liftClass v vTorsion
  let diff (t : State b.word) := zu t - zv t
  have high : integralSupportedAbove 2 diff := by
    intro t ht
    simp [diff,zuHigh t ht,zvHigh t ht]
  have twice : integralSpecialization diff = fun t => 2 * (u t - v t) := by
    rw [show diff = (fun t => zu t - zv t) from rfl,integralSpecialization_difference,zuTwice,zvTwice]
    funext t
    change 2 * u t - 2 * v t = 2 * (u t - v t)
    omega
  apply integral_bounds_of_binary_preimage b knot 2 high twice
  refine ⟨add wu wv,wuHigh.add wvHigh,?_⟩
  rw [show diff = (fun t => zu t - zv t) from rfl,modTwo_difference,D.map_add,wuBoundary,wvBoundary]
  funext t
  change ((ReducedScalars.modTwo zu t ^^ basis.degreeZero.val t) ^^
    (ReducedScalars.modTwo zv t ^^ basis.degreeZero.val t)) =
      (ReducedScalars.modTwo zu t ^^ ReducedScalars.modTwo zv t)
  simp [Bool.xor_left_comm,Bool.xor_comm]

/-- At the positive scalar discrepancy, the degree-one upper
subcomplex has exactly one nonzero class killed by two. -/
theorem positive_upper_order_two_unique (b : Braid) (knot : IsKnot b)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ u : State b.word → Int, IntegralUpperOrderTwoInDegree 2 1 u ∧
      ∀ v : State b.word → Int, IntegralUpperOrderTwoInDegree 2 1 v →
        IntegralBoundsAbove 2 (fun t => u t - v t) := by
  obtain ⟨basis⟩ := Reduction.positive_binary_upper_basis b knot table ten binary
  have below : ¬ rationalCanonicalClassAbove b 2 := by
    intro high
    have le := (rationalCanonicalClassAbove_iff b knot 2).mp high
    omega
  obtain ⟨u,v,high,vHigh,degree,_,_,cycle,twice,nonboundary,_⟩ :=
    upper_order_two_of_modTwo_above_rational b knot 2 ((binary 2).mpr (Int.le_refl _)) below
  have nonzero : IntegralUpperOrderTwoInDegree 2 1 u :=
    ⟨high,degree,cycle,⟨v,vHigh,twice⟩,fun ⟨w,hw,eq⟩ => nonboundary w hw eq⟩
  exact ⟨u,nonzero,fun _ => basis.integral_order_two_degree_one_unique knot nonzero⟩

/-- The cocycle is supported in both the upper cut and the given
homological degree. -/
def IntegralUpperCycleInDegree {n : Nat} {word : BraidWord n} (cutoff degree : Int)
    (u : State word → Int) : Prop :=
  integralSupportedAbove cutoff u ∧ (∀ t, t.bidegree.1 ≠ degree → u t = 0) ∧ integralSpecialization u = (fun _ => 0)

theorem IntegralUpperCycleInDegree.mul {n : Nat} {word : BraidWord n} {cutoff degree : Int}
    {v : State word → Int} (cycle : IntegralUpperCycleInDegree cutoff degree v) (a : Int) :
    IntegralUpperCycleInDegree cutoff degree (fun t => a * v t) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    change a * v t = 0
    rw [cycle.1 t ht,Int.mul_zero]
  · intro t outside
    change a * v t = 0
    rw [cycle.2.1 t outside,Int.mul_zero]
  · rw [integralSpecialization_scale,cycle.2.2]
    funext t
    exact Int.mul_zero _

theorem IntegralUpperCycleInDegree.sub {n : Nat} {word : BraidWord n} {cutoff degree : Int}
    {v w : State word → Int} (first : IntegralUpperCycleInDegree cutoff degree v)
    (second : IntegralUpperCycleInDegree cutoff degree w) :
    IntegralUpperCycleInDegree cutoff degree (fun t => v t - w t) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    change v t - w t = 0
    rw [first.1 t ht,second.1 t ht,Int.sub_self]
  · intro t outside
    change v t - w t = 0
    rw [first.2.1 t outside,second.2.1 t outside,Int.sub_self]
  · rw [integralSpecialization_difference,first.2.2,second.2.2]
    rfl

private theorem homogeneous_cycle_half_of_binary_bound (b : Braid) (knot : IsKnot b)
    (cutoff p : Int) {v : State b.word → Int} (cycle : IntegralUpperCycleInDegree cutoff p v)
    (bounds : BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo v)) :
    ∃ z, IntegralUpperCycleInDegree cutoff p z ∧ IntegralBoundsAbove cutoff (fun t => v t - 2 * z t) := by
  obtain ⟨z,zHigh,w,wHigh,eq⟩ := (modTwo_bounds_above_iff_divisible_by_two b knot cutoff cycle.1).mp bounds
  let half := projectHomological p z
  let adjust := projectHomological (p - 1) w
  have adjustHigh : integralSupportedAbove cutoff adjust := by
    intro t ht
    simp [adjust,projectHomological,wHigh t ht]
  have adjustment : integralSpecialization adjust = fun t => v t - 2 * half t := by
    rw [show adjust = projectHomological (p - 1) w from rfl,integralSpecialization_projectHomological,
      show p - 1 + 1 = p from by omega,eq]
    funext t
    by_cases same : t.bidegree.1 = p
    · simp [half,projectHomological,same]
    · simp [half,projectHomological,same,cycle.2.1 t same]
  have closed : integralSpecialization half = fun _ => 0 := by
    have comp := integralSpecialization_square adjust
    rw [adjustment,integralSpecialization_difference,integralSpecialization_scale,cycle.2.2] at comp
    funext t
    have value := congrFun comp t
    change 0 - 2 * integralSpecialization half t = 0 at value
    omega
  exact ⟨half,⟨fun t ht => by simp [half,projectHomological,zHigh t ht],
      fun t off => ite_eq_right off,closed⟩,adjust,adjustHigh,adjustment⟩

private theorem odd_annihilator_of_all_modTwo_bound (b : Braid) (knot : IsKnot b) (cutoff p : Int)
    (acyclic : RationalFiltration.AcyclicAbove (fun t : State b.word => t.bidegree.2)
      (specializedDifferential b.word) cutoff)
    (allBound : ∀ v, IntegralUpperCycleInDegree cutoff p v →
      BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo v)) :
    ∃ m : Int, m % 2 = 1 ∧ ∀ v : State b.word → Int, IntegralUpperCycleInDegree cutoff p v →
      IntegralBoundsAbove cutoff (fun t => m * v t) := by
  let kills (m : Int) := ∀ v, IntegralUpperCycleInDegree (word := b.word) cutoff p v →
      IntegralBoundsAbove cutoff (fun t => m * v t)
  have reduce (m : Int) (even : m % 2 = 0) (kill : kills m) : kills (m / 2) := by
    intro v hv
    obtain ⟨z,zCycle,related⟩ := homogeneous_cycle_half_of_binary_bound b knot cutoff p hv (allBound v hv)
    have sum := (related.mul (m / 2)).add (kill z zCycle)
    have eq : (fun t => (m / 2) * (v t - 2 * z t) + m * z t) = fun t => (m / 2) * v t := by
      funext t
      rw [Int.mul_sub, ← Int.mul_assoc, show (m / 2) * 2 = m from by omega, Int.sub_add_cancel]
    exact eq ▸ sum
  have normalize (size : Nat) : ∀ m : Int, m.natAbs ≤ size → m ≠ 0 → kills m →
      ∃ a : Int, a % 2 = 1 ∧ kills a := by
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro m bound nonzero kill
      by_cases odd : m % 2 = 1
      · exact ⟨m,odd,kill⟩
      · have even : m % 2 = 0 := by omega
        have double : m = 2 * (m / 2) := by omega
        have halfNonzero : m / 2 ≠ 0 := by omega
        have sizeEq := congrArg Int.natAbs double
        rw [Int.natAbs_mul] at sizeEq
        change m.natAbs = 2 * (m / 2).natAbs at sizeEq
        have positive := Int.natAbs_pos.mpr halfNonzero
        exact ih (m / 2).natAbs (by omega) (m / 2) (Nat.le_refl _) halfNonzero (reduce m even kill)
  obtain ⟨m,nonzero,annihilator⟩ := exists_integral_upper_annihilator b knot cutoff acyclic
  exact normalize m.natAbs m (Nat.le_refl _) nonzero (fun v cycle => annihilator v cycle.1 cycle.2.2)

/-- An order-two integral class in a rationally acyclic cut forces
some integral cocycle in its own degree to have nonzero mod-two reduction. -/
theorem exists_integral_upper_cycle_with_nonzero_modTwo (b : Braid) (knot : IsKnot b) {cutoff p : Int}
    (acyclic : RationalFiltration.AcyclicAbove (fun t : State b.word => t.bidegree.2)
      (specializedDifferential b.word) cutoff)
    {u : State b.word → Int} (torsion : IntegralUpperOrderTwoInDegree cutoff p u) :
    ∃ v, IntegralUpperCycleInDegree cutoff p v ∧
      ¬ BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo v) := by
  apply Classical.byContradiction
  intro none
  have bound (v : State b.word → Int) (cycle : IntegralUpperCycleInDegree cutoff p v) :
      BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo v) :=
    Classical.byContradiction (fun notBound => none ⟨v,cycle,notBound⟩)
  obtain ⟨m,odd,kill⟩ := odd_annihilator_of_all_modTwo_bound b knot cutoff p acyclic bound
  obtain ⟨high,degree,closed,twice,notBound⟩ := torsion
  have contradiction := (kill u ⟨high,degree,closed⟩).sub (twice.mul (m / 2))
  have eq : (fun t => m * u t - (m / 2) * (2 * u t)) = u := by
    funext t
    rw [← Int.mul_assoc,← Int.sub_mul,show m - (m / 2) * 2 = 1 from by omega,Int.one_mul]
  exact notBound (eq ▸ contradiction)

/-- The nonzero degree-one mod-two class in the exceptional
upper cut is represented by an integral degree-one cocycle. -/
theorem positive_upper_degree_one_liftable (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ v, IntegralUpperCycleInDegree 2 1 v ∧
      ¬ BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) 2 (ReducedScalars.modTwo v) := by
  obtain ⟨u,torsion,_⟩ := positive_upper_order_two_unique b knot table ten binary rational
  have acyclic := (rank_five_positive_rational_upper_cut_acyclic_iff b knot unit table ten rational 2).mpr
    (.inr (.inl rfl))
  exact exists_integral_upper_cycle_with_nonzero_modTwo b knot acyclic torsion

/-- All two-torsion in the exceptional integral upper subcomplex
is in homological degree one. -/
theorem positive_upper_no_order_two_outside_degree_one (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) {degree : Int}
    (outside : degree ≠ 1) {u : State b.word → Int}
    (torsion : IntegralUpperOrderTwoInDegree 2 degree u) : False := by
  obtain ⟨basis⟩ := Reduction.positive_binary_upper_basis b knot table ten binary
  by_cases two : degree = 2
  · subst degree
    obtain ⟨_,uDegree,_,⟨w,wHigh,twice⟩,notBound⟩ := torsion
    obtain ⟨z,zHigh,zDegree,zTwice⟩ := exists_homogeneous_upper_double_preimage
      (p := 1) wHigh (fun t off => uDegree t (by omega)) twice
    obtain ⟨v,vCycle,vNonboundary⟩ := positive_upper_degree_one_liftable b knot unit table ten binary rational
    let D := monomialComplex b.word
    let grade (t : State b.word) := t.bidegree.2
    have sameClass (x : Pivot.Vector (State b.word))
        (high : Above grade 2 x) (homogeneous : supportedIn (fun t => t.bidegree.1) 1 x)
        (closed : D.d x = zero) (nonboundary : ¬ BoundsAbove D grade 2 x) :
        BoundsAbove D grade 2 (add x basis.degreeOne.val) := by
      obtain ⟨a,a',ha,_,related⟩ := basis.spans high homogeneous closed
      rw [ha (by decide),Pivot.scale_false,Pivot.zero_add] at related
      cases a' with
      | false =>
        rw [Pivot.scale_false,Pivot.add_zero] at related
        exact (nonboundary related).elim
      | true => exact related
    have vTwice : integralSpecialization v = fun _ => 2 * (0 : Int) := by
      rw [vCycle.2.2]
      rfl
    obtain ⟨zh,zd,zc⟩ := modTwo_upper_cycle_of_double b 2 1 zHigh zDegree zTwice
    obtain ⟨vh,vd,vc⟩ := modTwo_upper_cycle_of_double b 2 1 vCycle.1 vCycle.2.1 vTwice
    have zNonboundary : ¬ BoundsAbove D grade 2 (ReducedScalars.modTwo z) :=
      fun bounds => notBound (integral_bounds_of_binary_preimage b knot 2 zHigh zTwice bounds)
    obtain ⟨a,aHigh,aBounds⟩ := sameClass (ReducedScalars.modTwo z) zh zd zc zNonboundary
    obtain ⟨e,eHigh,eBounds⟩ := sameClass (ReducedScalars.modTwo v) vh vd vc vNonboundary
    let diff (t : State b.word) := z t - v t
    have diffHigh : integralSupportedAbove 2 diff := by
      intro t ht
      simp [diff,zHigh t ht,vCycle.1 t ht]
    have diffTwice : integralSpecialization diff = fun t => 2 * u t := by
      rw [show diff = (fun t => z t - v t) from rfl,integralSpecialization_difference,zTwice,vCycle.2.2]
      funext t
      exact Int.sub_zero _
    apply notBound
    apply integral_bounds_of_binary_preimage b knot 2 diffHigh diffTwice
    refine ⟨add a e,aHigh.add eHigh,?_⟩
    rw [show diff = (fun t => z t - v t) from rfl,modTwo_difference,D.map_add,aBounds,eBounds]
    funext t
    change ((ReducedScalars.modTwo z t ^^ basis.degreeOne.val t) ^^
      (ReducedScalars.modTwo v t ^^ basis.degreeOne.val t)) =
        (ReducedScalars.modTwo z t ^^ ReducedScalars.modTwo v t)
    simp [Bool.xor_left_comm,Bool.xor_comm]
  · exact basis.no_integral_order_two_other_degrees knot outside two torsion

/-- In every degree except one, the upper boundary lattice is
saturated at all powers of two. -/
theorem positive_upper_no_two_primary_outside_degree_one (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) {degree : Int}
    (outside : degree ≠ 1) {u : State b.word → Int} (cycle : IntegralUpperCycleInDegree 2 degree u)
    (k : Nat) (killed : IntegralBoundsAbove 2 (fun t => (2 : Int)^k * u t)) : IntegralBoundsAbove 2 u := by
  induction k with
  | zero => simpa only [Int.pow_zero,Int.one_mul] using killed
  | succ k ih =>
    apply ih
    apply Classical.byContradiction
    intro nonboundary
    have doubled : IntegralBoundsAbove 2 (fun t => 2 * ((2 : Int)^k * u t)) := by
      simpa only [Int.pow_succ,← Int.mul_assoc,Int.mul_comm (2 : Int) ((2 : Int)^k)] using killed
    have high : integralSupportedAbove 2 (fun t => (2 : Int)^k * u t) := by
      intro t ht
      change (2 : Int)^k * u t = 0
      rw [cycle.1 t ht,Int.mul_zero]
    have grade (t : State b.word) (off : t.bidegree.1 ≠ degree) : (2 : Int)^k * u t = 0 := by
      rw [cycle.2.1 t off,Int.mul_zero]
    have closed : integralSpecialization (fun t => (2 : Int)^k * u t) = fun _ => 0 := by
      rw [integralSpecialization_scale,cycle.2.2]
      funext t
      exact Int.mul_zero _
    exact positive_upper_no_order_two_outside_degree_one b knot unit table ten binary rational outside
      ⟨high,grade,closed,doubled,nonboundary⟩

end Jones.Khovanov.RationalBarNatan
