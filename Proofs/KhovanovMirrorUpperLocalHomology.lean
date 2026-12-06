import Proofs.KhovanovMirrorUpperIntegralLift

/-! The upper cut on the mirror of the positive width-four discrepancy
has a single free generator after localizing the integers at two. -/

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State)
open MirrorCube
open IntegralIdempotents (canonicalCoordinate)

/-- An upper mirror boundary in the full rational complex already
bounds in the upper cut if the complementary primal cut is acyclic. -/
theorem rational_mirror_upper_boundary_of_acyclic_primal_cut (b : Braid) (knot : IsKnot b)
    (cutoff : Int)
    (acyclic : RationalFiltration.AcyclicAbove (fun s : State b.word => s.bidegree.2)
      (specializedDifferential b.word) cutoff)
    (z : State (mirrorWord b.word) → Rat)
    (high : RationalFiltration.Filtered (fun s => s.bidegree.2) (1-cutoff) z)
    (boundary : ∃ w, specializedDifferential (mirrorWord b.word) w = z) :
    ∃ w, RationalFiltration.Filtered (fun s => s.bidegree.2) (1-cutoff) w ∧
      specializedDifferential (mirrorWord b.word) w = z := by
  let d := specializedDifferential b.word
  let dm := specializedDifferential (mirrorWord b.word)
  obtain ⟨w,wEq⟩ := boundary
  obtain ⟨H,stays,preimage⟩ := exists_linear_upper_boundary_preimages b knot cutoff
  obtain ⟨y,evaluate⟩ := exists_rationalMirrorPair_precompose H w
  have killsCycles (v : State b.word → Rat)
      (vHigh : RationalFiltration.Filtered (fun s => s.bidegree.2) cutoff v)
      (closed : d v = RationalFiltration.zero) : rationalMirrorPair v w = 0 := by
    obtain ⟨u,uHigh,uEq⟩ := acyclic v vHigh closed
    change d u = v at uEq
    rw [← uEq,show d = specializedDifferential b.word from rfl,rationalMirrorPair_differential,wEq]
    exact rationalMirrorPair_above uHigh high (by omega)
  let x := RationalFiltration.sub w (dm y)
  have xEq : dm x = z := by
    change dm (RationalFiltration.sub w (dm y)) = z
    rw [dm.map_sub,show dm w = z from wEq,show dm (dm y) = RationalFiltration.zero from
      specializedDifferential_square y]
    funext t
    change z t - 0 = z t
    rw [Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero]
  refine ⟨x,rationalMirrorPair_annihilator_above (q := cutoff) ?_,xEq⟩
  intro v vHigh
  have vanish := killsCycles (RationalFiltration.sub v (H (d v)))
    (fun s hs => by
      change v s - H (d v) s = 0
      rw [vHigh s hs,stays _ s hs,Rat.sub_self]) (by
      rw [d.map_sub,show d (H (d v)) = d v from preimage v vHigh]
      funext t
      exact Rat.sub_self)
  rw [rationalMirrorPair_sub_left] at vanish
  change rationalMirrorPair v (RationalFiltration.sub w (dm y)) = 0
  rw [rationalMirrorPair_sub_right,show dm = specializedDifferential (mirrorWord b.word) from rfl,
    ← rationalMirrorPair_differential,evaluate]
  exact vanish

open ConcreteCube (mem_states states states_nodup)
open Pivot (Above BoundsAbove add scale zero)
open Reduction (braidNormalForm braidFilteredModel homologyDegrees)
open BarNatanConjugation (monomialComplex)
open BasepointSaddle (mul_sum_map sum_sub_map)
open UnreducedCube (parity)

/-- When the only ordinary basis element at or above zero has
bidegree (0,0), a non-boundary binary upper cycle spans the upper
homology. -/
theorem negative_widthFour_binary_upper_generated (b : Braid)
    (table : (homologyDegrees b).Perm Reduction.negativeAmbiguousWidthFourTable)
    (g : State b.word → Bool) (gHigh : Above (fun t => t.bidegree.2) 0 g)
    (gClosed : (monomialComplex b.word).d g = zero)
    (nonboundary : ¬ BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) 0 g) :
    ∀ v : State b.word → Bool, Above (fun t => t.bidegree.2) 0 v →
      (monomialComplex b.word).d v = zero →
      ∃ a : Bool, BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) 0 (add v (scale a g)) := by
  let c := (braidNormalForm b).terminal
  let model := braidFilteredModel b
  let D := monomialComplex b.word
  have listed : (c.nodes.map c.degree).Perm Reduction.negativeAmbiguousWidthFourTable := table
  have nodup : Reduction.negativeAmbiguousWidthFourTable.Nodup := by decide +kernel
  have distinct := Reduction.injective_of_nodup_complete_map c.nodes c.degree c.complete (listed.nodup_iff.mpr nodup)
  have present : (0,0) ∈ Reduction.negativeAmbiguousWidthFourTable := by decide +kernel
  obtain ⟨entry,_,atZero⟩ := List.mem_map.mp (listed.mem_iff.mpr present)
  have onlyZero : ∀ a ∈ Reduction.negativeAmbiguousWidthFourTable, 0 ≤ a.2 → a = (0,0) := by decide +kernel
  have off (u : State b.word → Bool) (uHigh : Above (fun t => t.bidegree.2) 0 u)
      (t : c.Index) (different : t ≠ entry) : model.lowerVector u t = false := by
    have low : (c.degree t).2 < 0 := by
      apply Int.lt_of_not_ge
      intro high
      have reflected := onlyZero (c.degree t) (listed.mem_iff.mp (List.mem_map_of_mem (c.complete t))) high
      exact different (distinct (reflected.trans atZero.symm))
    exact model.lower_above uHigh t low
  have gRead : model.lowerVector g entry = true := by
    cases read : model.lowerVector g entry with
    | true => rfl
    | false =>
      exfalso
      apply nonboundary
      apply model.bounds_above_of_lower gHigh gClosed
      have gz : model.lowerVector g = zero := by
        funext t
        by_cases same : t = entry
        · simpa only [zero,same] using read
        · exact off g gHigh t same
      exact ⟨zero,fun _ _ => rfl,model.transferred.map_zero.trans gz.symm⟩
  intro v vHigh vClosed
  let a := model.lowerVector v entry
  refine ⟨a,?_⟩
  have scaleHigh : Above (fun t => t.bidegree.2) 0 (scale a g) := by
    intro t ht
    rw [Pivot.scale,gHigh t ht,Bool.and_false]
  have sumHigh := vHigh.add scaleHigh
  have sumClosed : D.d (add v (scale a g)) = zero := by
    rw [D.map_add,D.map_scale,vClosed,gClosed]
    cases a <;> rfl
  apply model.bounds_above_of_lower sumHigh sumClosed
  have zeroRead : model.lowerVector (add v (scale a g)) = zero := by
    funext t
    by_cases same : t = entry
    · subst t
      have readScale : model.lowerVector (scale a g) entry = a := by
        cases ha : a with
        | false =>
          change model.lowerVector zero entry = false
          rw [model.lower_zero]
          rfl
        | true => exact gRead
      have read := congrFun (model.lower_add v (scale a g)) entry
      change model.lowerVector (add v (scale a g)) entry =
        (a ^^ model.lowerVector (scale a g) entry) at read
      rw [read,readScale,Bool.xor_self]
      rfl
    · exact off _ sumHigh t same
  exact ⟨zero,fun _ _ => rfl,model.transferred.map_zero.trans zeroRead.symm⟩

private def UpperCoordinateKernel (b : Braid) (cutoff : Int) (z : State b.word → Int) : Prop :=
  integralSupportedAbove cutoff z ∧ integralSpecialization z = (fun _ => 0) ∧ canonicalCoordinate b.word z = 0

private theorem rational_upper_boundary_of_mirror_kernel (b : Braid) (knot : IsKnot b)
    (acyclic : RationalFiltration.AcyclicAbove (fun s : State b.word => s.bidegree.2)
      (specializedDifferential b.word) 2)
    (z : State (mirrorWord b.word) → Int) (kernel : UpperCoordinateKernel (mirror b) 0 z) :
    ∃ v : State (mirrorWord b.word) → Rat, RationalFiltration.Filtered (fun s => s.bidegree.2) 0 v ∧
      specializedDifferential (mirrorWord b.word) v = rationalize z := by
  let b' := mirror b
  let knot' := (mirror_knot b).mpr knot
  change State b'.word → Int at z
  change UpperCoordinateKernel b' 0 z at kernel
  let cycle : (specializedComplex b'.word).Cycle := ⟨rationalize z,by
    change specializedDifferential b'.word (rationalize z) = RationalFiltration.zero
    rw [← rationalize_integralSpecialization,kernel.2.1]
    rfl⟩
  obtain ⟨w,eq⟩ := canonicalCycle_boundary_difference b' knot' cycle
  have coordinateZero : canonicalCoordinateRat b'.word cycle.val = 0 := by
    change canonicalCoordinateRat b'.word (rationalize z) = 0
    rw [canonicalCoordinateRat_rationalize,kernel.2.2,Rat.intCast_zero]
  have full : specializedDifferential b'.word w = rationalize z := by
    rw [eq,coordinateZero]
    funext t
    change (z t : Rat) - 0 * (canonicalCycle b'.word).val t = (z t : Rat)
    rw [Rat.zero_mul,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero]
  have refHigh : RationalFiltration.Filtered (fun s => s.bidegree.2) (1-2) (rationalize z) := by
    intro t ht
    have low : t.bidegree.2 < 0 := by change t.bidegree.2 < 1-2 at ht; omega
    change (z t : Rat) = 0
    rw [kernel.1 t low,Rat.intCast_zero]
  obtain ⟨v,vHigh,vEq⟩ :=
    rational_mirror_upper_boundary_of_acyclic_primal_cut b knot 2 acyclic (rationalize z) refHigh ⟨w,full⟩
  refine ⟨v,fun t ht => ?_,vEq⟩
  have even := Reduction.state_quantum_even b' knot' t
  change t.bidegree.2 % 2 = 0 at even
  change t.bidegree.2 < 0 at ht
  exact vHigh t (by change t.bidegree.2 < 1-2; omega)

private theorem coordinate_sub_scale {n : Nat} {w : BraidWord n} (u v : State w → Int) (a : Int) :
    canonicalCoordinate w (fun t => u t - a * v t) =
      canonicalCoordinate w u - a * canonicalCoordinate w v := by
  simp only [canonicalCoordinate,Int.sub_mul,sum_sub_map,Int.mul_assoc,mul_sum_map]

private theorem coordinate_boundary_zero {n : Nat} {w : BraidWord n} {q : Int} {u : State w → Int}
    (boundary : IntegralBoundsAbove q u) : canonicalCoordinate w u = 0 := by
  obtain ⟨v,_,eq⟩ := boundary
  rw [← eq,IntegralIdempotents.canonicalCoordinate_integralSpecialization]

private theorem binary_upper_of_integral (b : Braid) (cutoff : Int) {v : State b.word → Int}
    (high : integralSupportedAbove cutoff v) (closed : integralSpecialization v = fun _ => 0) :
    Above (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo v) ∧
      (monomialComplex b.word).d (ReducedScalars.modTwo v) = zero := by
  constructor
  · intro t ht
    change parity (v t) = false
    rw [high t ht]
    rfl
  · rw [← modTwo_integralSpecialization,closed]
    rfl

private theorem upper_half_of_binary_bound (b : Braid) (knot : IsKnot b) (cutoff : Int)
    {u : State b.word → Int} (high : integralSupportedAbove cutoff u)
    (closed : integralSpecialization u = fun _ => 0)
    (bound : BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo u)) :
    ∃ v : State b.word → Int, integralSupportedAbove cutoff v ∧
      integralSpecialization v = (fun _ => 0) ∧ IntegralBoundsAbove cutoff (fun t => u t - 2 * v t) := by
  obtain ⟨v,vHigh,w,wHigh,wEq⟩ := (modTwo_bounds_above_iff_divisible_by_two b knot cutoff high).mp bound
  refine ⟨v,vHigh,?_,w,wHigh,wEq⟩
  have square := integralSpecialization_square w
  rw [wEq,integralSpecialization_difference,integralSpecialization_scale,closed] at square
  funext t
  have d := congrFun square t
  change 0 - 2 * integralSpecialization v t = 0 at d
  omega

private theorem negative_upper_kernel_two_divisible (b : Braid) (knot : IsKnot b)
    (table : (homologyDegrees b).Perm Reduction.negativeAmbiguousWidthFourTable)
    (e : Nat) (g : State b.word → Int) (gHigh : integralSupportedAbove 0 g)
    (gClosed : integralSpecialization g = fun _ => 0)
    (nonboundary : ¬ BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) 0 (ReducedScalars.modTwo g))
    (detects : ¬ (2 : Int)^(e+1) ∣ canonicalCoordinate b.word g)
    (divisible : ∀ v : State b.word → Int, integralSupportedAbove 0 v →
      integralSpecialization v = (fun _ => 0) → (2 : Int)^e ∣ canonicalCoordinate b.word v) :
    ∀ u, UpperCoordinateKernel b 0 u → ∃ v, UpperCoordinateKernel b 0 v ∧
      IntegralBoundsAbove 0 (fun t => u t - 2 * v t) := by
  rintro u ⟨uHigh,uClosed,coordZero⟩
  have ⟨gBinHigh,gBinClosed⟩ := binary_upper_of_integral b 0 gHigh gClosed
  have ⟨uBinHigh,uBinClosed⟩ := binary_upper_of_integral b 0 uHigh uClosed
  obtain ⟨a,spans⟩ := negative_widthFour_binary_upper_generated b table
    (ReducedScalars.modTwo g) gBinHigh gBinClosed nonboundary (ReducedScalars.modTwo u) uBinHigh uBinClosed
  have uBound : BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) 0 (ReducedScalars.modTwo u) := by
    cases a with
    | false =>
      simpa only [show scale false (ReducedScalars.modTwo g) = zero from rfl,Pivot.add_zero] using spans
    | true =>
      exfalso
      let diff (t : State b.word) := u t - g t
      have diffHigh : integralSupportedAbove 0 diff := fun t ht => by simp [diff,uHigh t ht,gHigh t ht]
      have diffClosed : integralSpecialization diff = fun _ => 0 := by
        change integralSpecialization (fun t => u t - g t) = _
        rw [integralSpecialization_difference,uClosed,gClosed]
        rfl
      have diffBound : BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) 0 (ReducedScalars.modTwo diff) := by
        rw [show diff = (fun t => u t - g t) from rfl,modTwo_difference]
        exact spans
      obtain ⟨v,vHigh,vClosed,eq⟩ := upper_half_of_binary_bound b knot 0 diffHigh diffClosed diffBound
      have value := coordinate_boundary_zero eq
      rw [coordinate_sub_scale,show canonicalCoordinate b.word diff =
        canonicalCoordinate b.word u - canonicalCoordinate b.word g by
          simp only [diff,canonicalCoordinate,Int.sub_mul,sum_sub_map],coordZero] at value
      obtain ⟨k,hk⟩ := divisible v vHigh vClosed
      apply detects
      refine ⟨-k,?_⟩
      have cEq : canonicalCoordinate b.word g = -(2 * canonicalCoordinate b.word v) := by omega
      rw [cEq,hk,Int.pow_succ,Int.mul_neg,Int.mul_comm ((2 : Int)^e) 2,Int.mul_assoc]
  obtain ⟨v,vHigh,vClosed,eq⟩ := upper_half_of_binary_bound b knot 0 uHigh uClosed uBound
  have value := coordinate_boundary_zero eq
  rw [coordinate_sub_scale,coordZero] at value
  exact ⟨v,⟨vHigh,vClosed,by omega⟩,eq⟩

private theorem mirror_upper_kernel_has_odd_annihilator (b : Braid) (knot : IsKnot b)
    (table : (homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (acyclic : RationalFiltration.AcyclicAbove (fun s : State b.word => s.bidegree.2)
      (specializedDifferential b.word) 2) (e : Nat)
    (g : State (mirrorWord b.word) → Int) (gHigh : integralSupportedAbove 0 g)
    (gClosed : integralSpecialization g = fun _ => 0)
    (nonboundary : ¬ BoundsAbove (monomialComplex (mirrorWord b.word)) (fun t => t.bidegree.2) 0 (ReducedScalars.modTwo g))
    (detects : ¬ (2 : Int)^(e+1) ∣ canonicalCoordinate (mirrorWord b.word) g)
    (divisible : ∀ v : State (mirrorWord b.word) → Int, integralSupportedAbove 0 v →
      integralSpecialization v = (fun _ => 0) → (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) v) :
    ∃ m : Int, m % 2 = 1 ∧ ∀ z, UpperCoordinateKernel (mirror b) 0 z →
      IntegralBoundsAbove 0 (fun t => m * z t) := by
  let b' := mirror b
  let knot' := (mirror_knot b).mpr knot
  obtain ⟨a,nonzero,clear⟩ := exists_integral_upper_boundary_denominator b' knot' 0
  have kill (z : State b'.word → Int) (kernel : UpperCoordinateKernel b' 0 z) :
      IntegralBoundsAbove 0 (fun t => a * z t) :=
    clear z (rational_upper_boundary_of_mirror_kernel b knot acyclic z kernel)
  have mirrorTable := (ordinaryMirror_width_four_table b).mp table
  exact exists_odd_multiplier_of_upper_two_divisibility 0 (UpperCoordinateKernel b' 0)
    ⟨a,nonzero,kill⟩
    (negative_upper_kernel_two_divisible b' knot' mirrorTable e g gHigh gClosed nonboundary detects divisible)

private theorem coordinate_scale {n : Nat} {w : BraidWord n} (a : Int) (z : State w → Int) :
    canonicalCoordinate w (fun t => a * z t) = a * canonicalCoordinate w z := by
  simp only [canonicalCoordinate,Int.mul_assoc,mul_sum_map]

/-- At the mirror cutoff zero, the exceptional upper homology over
the integers localized at two is free on one degree-zero generator.
The canonical coordinate embeds it in the localized integers with
image the ideal generated by the order of the primal two-primary
group. Odd multipliers express the localization directly. -/
theorem positive_widthFour_mirror_upper_local_homology (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ (e : Nat) (g : State b.word → Int) (z : State (mirrorWord b.word) → Int) (d : Int),
      0 < e ∧ IntegralUpperCycleInDegree 2 1 g ∧
      (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^e ∣ m) ∧
      IntegralUpperCycleInDegree 0 0 z ∧ d % 2 = 1 ∧
      (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) z ∧
      (¬ (2 : Int)^(e+1) ∣ canonicalCoordinate (mirrorWord b.word) z) ∧
      (∀ v : State (mirrorWord b.word) → Int, integralSupportedAbove 0 v →
        integralSpecialization v = (fun _ => 0) →
        (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) v ∧
        (∃ k : Int, IntegralBoundsAbove 0 (fun t => d * v t - k * z t)) ∧
        ((∃ a : Int, a % 2 = 1 ∧ IntegralBoundsAbove 0 (fun t => a * v t)) ↔
          canonicalCoordinate (mirrorWord b.word) v = 0)) ∧
      ∀ m : Int, IntegralBoundsAbove 0 (fun t => m * z t) ↔ m = 0 := by
  obtain ⟨e,g,positive,cycle,period,divisible,z,zCycle,valuation,detects,nonboundary⟩ :=
    positive_upper_order_detected_by_integral_mirror_coordinate b knot unit table ten binary rational
  have acyclic := (rank_five_positive_rational_upper_cut_acyclic_iff b knot unit table ten rational 2).mpr
    (.inr (.inl rfl))
  obtain ⟨p,pOdd,kill⟩ := mirror_upper_kernel_has_odd_annihilator b knot table acyclic e
    z zCycle.1 zCycle.2.2 nonboundary detects divisible
  obtain ⟨a,aEq⟩ := valuation
  have aOdd : a % 2 = 1 := by
    apply Classical.byContradiction
    intro notOdd
    have even : a = 2 * (a / 2) := by omega
    apply detects
    refine ⟨a / 2,?_⟩
    rw [aEq,Int.pow_succ,Int.mul_assoc]
    exact congrArg (fun x => (2 : Int)^e * x) even
  let d := p*a
  have dOdd : d % 2 = 1 := by
    change (p*a) % 2 = 1
    rw [Int.mul_emod,pOdd,aOdd]
    decide
  refine ⟨e,g,z,d,positive,cycle,period,zCycle,dOdd,⟨a,aEq⟩,detects,?_,?_⟩
  · intro v high closed
    have div := divisible v high closed
    refine ⟨div,?_,?_⟩
    · obtain ⟨k,kEq⟩ := div
      let u (t : State (mirrorWord b.word)) := a * v t - k * z t
      have uHigh : integralSupportedAbove 0 u := fun t ht => by simp [u,high t ht,zCycle.1 t ht]
      have uClosed : integralSpecialization u = (fun _ => 0) := by
        change integralSpecialization (fun t => a * v t - k * z t) = _
        rw [integralSpecialization_difference,integralSpecialization_scale,integralSpecialization_scale,
          closed,zCycle.2.2]
        funext t
        simp
      have uZero : canonicalCoordinate (mirrorWord b.word) u = 0 := by
        change canonicalCoordinate (mirrorWord b.word) (fun t => a * v t - k * z t) = 0
        rw [coordinate_sub_scale,coordinate_scale,kEq,aEq,
          show a * ((2 : Int)^e * k) = k * ((2 : Int)^e * a) by ac_rfl,Int.sub_self]
      have boundary := kill u ⟨uHigh,uClosed,uZero⟩
      refine ⟨p*k,?_⟩
      have eq : (fun t => p * u t) = fun t => d * v t - (p*k) * z t := by
        funext t
        simp only [u,d,Int.mul_sub,Int.mul_assoc]
      exact eq ▸ boundary
    · constructor
      · rintro ⟨m,odd,boundary⟩
        have eq := coordinate_boundary_zero boundary
        rw [coordinate_scale] at eq
        exact (Int.mul_eq_zero.mp eq).resolve_left (by
          intro h
          rw [h] at odd
          contradiction)
      · intro coord
        exact ⟨p,pOdd,kill v ⟨high,closed,coord⟩⟩
  · intro m
    constructor
    · intro bound
      have eq := coordinate_boundary_zero bound
      rw [coordinate_scale] at eq
      exact (Int.mul_eq_zero.mp eq).resolve_right (fun h => detects (by rw [h]; exact Int.dvd_zero _))
    · rintro rfl
      refine ⟨fun _ => 0,fun _ _ => rfl,?_⟩
      simp only [Int.zero_mul,integralSpecialization_zero]

/-- The localized upper homology in every nonzero mirror degree
vanishes in the exceptional case. -/
theorem positive_widthFour_mirror_upper_odd_bounds_off_degree_zero (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0)
    (degree : Int) (off : degree ≠ 0) (v : State (mirrorWord b.word) → Int)
    (cycle : IntegralUpperCycleInDegree 0 degree v) :
    ∃ a : Int, a % 2 = 1 ∧ IntegralBoundsAbove 0 (fun t => a * v t) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,classify,_⟩ :=
    positive_widthFour_mirror_upper_local_homology b knot unit table ten binary rational
  have projected : projectHomological 0 v = fun _ => 0 := by
    funext t
    by_cases same : t.bidegree.1 = 0
    · simp [projectHomological,same,cycle.2.1 t (fun h => off (h.symm.trans same))]
    · exact ite_eq_right same
  have coord := canonicalCoordinate_projectHomological v
  rw [projected] at coord
  simp only [canonicalCoordinate,Int.zero_mul,UnreducedCube.sum_const_zero] at coord
  exact ((classify v cycle.1 cycle.2.2).2.2).mpr coord.symm

end Jones.Khovanov.RationalBarNatan
