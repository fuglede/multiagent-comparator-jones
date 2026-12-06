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

private theorem integralSpecialization_difference (b : Braid) (v w : State b.word → Int) :
    integralSpecialization (fun t => v t - w t) =
      fun t => integralSpecialization v t - integralSpecialization w t := by
  rw [show (fun t => v t - w t) = (fun t => v t + (-1) * w t) from funext (fun t => by omega),
    integralSpecialization_add,integralSpecialization_scale]
  funext t
  change integralSpecialization v t + (-1) * integralSpecialization w t =
    integralSpecialization v t - integralSpecialization w t
  omega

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

end Jones.Khovanov.RationalBarNatan
