import Proofs.KhovanovLowerCongruenceCertificate
import Proofs.KhovanovMirrorTraceInverse

/-! The integral trace pairing identifies the separating functionals
for a lower congruence with modular cocycles on the mirror. -/

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State states mem_states)
open MirrorCube
open IntegralIdempotents (canonicalVector canonicalCoordinate)

variable {n : Nat} {w : BraidWord n}

private theorem traceRead_supported {q : Int} {z : State (mirrorWord w) → Int}
    (high : integralSupportedAbove (1-q) z) : integralSupportedBelow q (traceRead z) := by
  intro s hs
  unfold traceRead
  rw [← UnreducedCube.sum_const_zero (states w)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases off : signedTraceMatrix s t = 0
  · rw [off,Int.zero_mul]
  · have bound := signedTraceMatrix_quantum s t off
    rw [high (mirrorState t) (by omega),Int.mul_zero]

private theorem traceRead_dvd {m : Int} {z : State (mirrorWord w) → Int} (dvd : ∀ t, m ∣ z t) :
    ∀ s, m ∣ traceRead z s := by
  intro s
  unfold traceRead
  exact sum_dvd_of_terms _ _ _ (fun t _ => Int.dvd_mul_of_dvd_right (dvd (mirrorState t)))

private theorem traceDual_dvd {m : Int} {a : State w → Int} (dvd : ∀ s, m ∣ a s) :
    ∀ t, m ∣ signedTraceDual a t := by
  intro t
  unfold signedTraceDual
  exact sum_dvd_of_terms _ _ _ (fun s _ => Int.dvd_mul_of_dvd_right (dvd s))

private theorem pair_dvd_of_dvd_right {m : Int} (v : State w → Int)
    {z : State (mirrorWord w) → Int} (dvd : ∀ t, m ∣ z t) :
    m ∣ signedDeformedMirrorPair v z := by
  rw [signedDeformedMirrorPair_traceRead]
  exact sum_dvd_of_terms _ _ _ (fun s _ => Int.dvd_mul_of_dvd_right (traceRead_dvd dvd s))

private theorem traceRead_dvd_of_pair {m : Int} {z : State (mirrorWord w) → Int}
    (dvd : ∀ v, m ∣ signedDeformedMirrorPair v z) : ∀ s, m ∣ traceRead z s := by
  intro s
  have delta := dvd (fun t => if t == s then 1 else 0)
  rw [signedDeformedMirrorPair_traceRead] at delta
  have read (t : State w) : (if t == s then (1 : Int) else 0) * traceRead z t =
      if t == s then traceRead z t else 0 := by split <;> simp
  simp only [read] at delta
  rw [UnreducedCube.sum_delta_int (states w) (ConcreteCube.states_nodup _) s (mem_states s)] at delta
  exact delta

private theorem dvd_of_pair_dvd {m : Int} {z : State (mirrorWord w) → Int}
    (dvd : ∀ v, m ∣ signedDeformedMirrorPair v z) : ∀ t, m ∣ z t :=
  signedTraceDual_traceRead z ▸ traceDual_dvd (traceRead_dvd_of_pair dvd)

/-- Failure of a lower congruence is exactly detection by a
modular mirror cocycle in the complementary quantum filtration. -/
theorem not_canonicalLowerBoundaryModTwoPower_iff_mirror_cocycle (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) :
    ¬ canonicalLowerBoundaryModTwoPower b cutoff j ↔
      ∃ z : State (mirrorWord b.word) → Int, integralSupportedAbove (1-cutoff) z ∧
        (∀ t, (2 : Int)^j ∣ integralSpecialization z t) ∧
        ¬ (2 : Int)^j ∣ signedDeformedMirrorPair (canonicalVector b.word) z := by
  rw [not_canonicalLowerBoundaryModTwoPower_iff_functional b knot cutoff j]
  constructor
  · rintro ⟨a,below,kills,detects⟩
    let z := signedTraceDual a
    have read (v : State b.word → Int) :
        signedDeformedMirrorPair v z = TwoPowerCongruence.dot (states b.word) v a :=
      signedDeformedMirrorPair_signedTraceDual v a
    refine ⟨z,?_,?_,by rwa [read]⟩
    · intro t ht
      exact signedTraceDual_filtration (q := cutoff-1) (a := a)
        (fun s hs => below s (by omega)) t (by omega)
    · apply dvd_of_pair_dvd
      intro v
      rw [← signedDeformedMirrorPair_differential,read]
      exact kills v
  · rintro ⟨z,high,closed,detects⟩
    refine ⟨traceRead z,traceRead_supported high,fun v => ?_,by
      simpa only [TwoPowerCongruence.dot,signedDeformedMirrorPair_traceRead] using detects⟩
    rw [TwoPowerCongruence.dot,← signedDeformedMirrorPair_traceRead,signedDeformedMirrorPair_differential]
    exact pair_dvd_of_dvd_right v closed

open IntegralIdempotents (canonicalWeight canonicalCoordinate_integralSpecialization
  canonicalCoordinate_canonicalVector integralSpecialization_canonicalVector)
open BasepointSaddle (mul_sum_map sum_sub_map)
open UnreducedCube (parity sum_const_zero)

private theorem pair_zero_left (z : State (mirrorWord w) → Int) :
    signedDeformedMirrorPair (fun _ => 0) z = 0 := by
  simp only [signedDeformedMirrorPair_traceRead,Int.zero_mul,sum_const_zero]

private theorem pair_sub (v : State w → Int) (z y : State (mirrorWord w) → Int) :
    signedDeformedMirrorPair v (fun t => z t - y t) =
      signedDeformedMirrorPair v z - signedDeformedMirrorPair v y := by
  simp only [signedDeformedMirrorPair,Int.mul_sub,sum_sub_map]

private theorem pair_scale (v : State w → Int) (a : Int) (z : State (mirrorWord w) → Int) :
    signedDeformedMirrorPair v (fun t => a * z t) = a * signedDeformedMirrorPair v z := by
  simp only [signedDeformedMirrorPair,mul_sum_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  ac_rfl

private theorem canonical_pair_closed (b : Braid) (knot : IsKnot b)
    (z : State (mirrorWord b.word) → Int) (closed : integralSpecialization z = fun _ => 0) :
    signedDeformedMirrorPair (canonicalVector b.word) z =
      canonicalCoordinate (mirrorWord b.word) z *
        signedDeformedMirrorPair (canonicalVector b.word) (canonicalVector (mirrorWord b.word)) := by
  let c := canonicalVector b.word
  let cm := canonicalVector (mirrorWord b.word)
  let a := canonicalCoordinate (mirrorWord b.word) z
  obtain ⟨oddFactor,odd,u,bounds⟩ :=
    integral_canonical_difference_odd_boundary (mirror b) ((mirror_knot b).mpr knot) z closed
  change State (mirrorWord b.word) → Int at u
  change integralSpecialization u = fun t => oddFactor * (z t - a * cm t) at bounds
  have paired := signedDeformedMirrorPair_differential c u
  rw [show integralSpecialization c = (fun _ => 0) from integralSpecialization_canonicalVector b.word,
    pair_zero_left,bounds,pair_scale,pair_sub,pair_scale] at paired
  have nonzero : oddFactor ≠ 0 := by
    intro eq
    simp [eq,parity] at odd
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp paired.symm).resolve_left nonzero)

/-- The two integral canonical generators have a unit trace pairing. -/
theorem canonical_mirror_pair_is_unit (b : Braid) (knot : IsKnot b) :
    ∃ a : Int, a * signedDeformedMirrorPair (canonicalVector b.word)
      (canonicalVector (mirrorWord b.word)) = 1 := by
  let y := signedTraceDual (canonicalWeight b.word)
  have read (v : State b.word → Int) :
      signedDeformedMirrorPair v y = canonicalCoordinate b.word v :=
    signedDeformedMirrorPair_signedTraceDual v (canonicalWeight b.word)
  have yClosed : integralSpecialization y = fun _ => 0 := by
    funext t
    apply Int.zero_dvd.mp
    apply dvd_of_pair_dvd (m := 0)
    intro v
    rw [← signedDeformedMirrorPair_differential,read,canonicalCoordinate_integralSpecialization]
    exact Int.dvd_zero _
  refine ⟨canonicalCoordinate (mirrorWord b.word) y,?_⟩
  rw [← canonical_pair_closed b knot y yClosed,read,canonicalCoordinate_canonicalVector]

private theorem dvd_iff_of_sub_dvd {m x y : Int} (difference : m ∣ x - y) : (m ∣ x) ↔ (m ∣ y) := by
  constructor
  · intro hx
    have d := Int.dvd_sub hx difference
    rwa [show x - (x - y) = y by omega] at d
  · intro hy
    simpa only [Int.sub_add_cancel] using Int.dvd_add difference hy

/-- On modular mirror cocycles, the canonical pairing detects the
same power-of-two divisibility as the mirror canonical coordinate. -/
theorem dvd_canonical_mirror_pair_iff (b : Braid) (knot : IsKnot b) (j : Nat)
    (z : State (mirrorWord b.word) → Int) (modular : ∀ t, (2 : Int)^j ∣ integralSpecialization z t) :
    ((2 : Int)^j ∣ signedDeformedMirrorPair (canonicalVector b.word) z) ↔
      (2 : Int)^j ∣ canonicalCoordinate (mirrorWord b.word) z := by
  let m := (2 : Int)^j
  let u (t : State (mirrorWord b.word)) := integralSpecialization z t / m
  have multiple : integralSpecialization z = fun t => m * u t :=
    funext fun t => (Int.mul_ediv_cancel' (modular t)).symm
  have sat := integralSpecialization_saturatedAtTwo (mirror b) ((mirror_knot b).mpr knot)
  obtain ⟨v,hv⟩ := IntegralRank.SaturatedAtTwo.power sat j u z multiple
  change State (mirrorWord b.word) → Int at v
  change integralSpecialization v = u at hv
  let y (t : State (mirrorWord b.word)) := z t - m * v t
  have closed : integralSpecialization y = fun _ => 0 := by
    change integralSpecialization (fun t => z t - m * v t) = _
    rw [integralSpecialization_difference,integralSpecialization_scale,multiple,hv]
    funext t
    exact Int.sub_self _
  let c := canonicalVector b.word
  have pairDiff : m ∣ signedDeformedMirrorPair c z - signedDeformedMirrorPair c y := by
    refine ⟨signedDeformedMirrorPair c v,?_⟩
    change signedDeformedMirrorPair c z - signedDeformedMirrorPair c (fun t => z t - m * v t) = _
    rw [pair_sub,pair_scale]
    omega
  have coordinateDiff :
      m ∣ canonicalCoordinate (mirrorWord b.word) z - canonicalCoordinate (mirrorWord b.word) y := by
    refine ⟨canonicalCoordinate (mirrorWord b.word) v,?_⟩
    simp only [y,canonicalCoordinate,Int.sub_mul,sum_sub_map,Int.mul_assoc,mul_sum_map]
    omega
  rw [dvd_iff_of_sub_dvd pairDiff,dvd_iff_of_sub_dvd coordinateDiff]
  rw [canonical_pair_closed b knot y closed]
  obtain ⟨i,inverse⟩ := canonical_mirror_pair_is_unit b knot
  constructor
  · intro h
    have mul := Int.dvd_mul_of_dvd_right (b := i) h
    rw [show i * (canonicalCoordinate (mirrorWord b.word) y *
          signedDeformedMirrorPair (canonicalVector b.word) (canonicalVector (mirrorWord b.word))) =
        (i * signedDeformedMirrorPair (canonicalVector b.word) (canonicalVector (mirrorWord b.word))) *
          canonicalCoordinate (mirrorWord b.word) y by ac_rfl, inverse, Int.one_mul] at mul
    exact mul
  · exact Int.dvd_mul_of_dvd_left

/-- A failed lower congruence has a mirror cocycle of complementary
filtration whose canonical coordinate is nonzero modulo the modulus. -/
theorem not_canonicalLowerBoundaryModTwoPower_iff_mirror_coordinate (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) :
    ¬ canonicalLowerBoundaryModTwoPower b cutoff j ↔
      ∃ z : State (mirrorWord b.word) → Int, integralSupportedAbove (1-cutoff) z ∧
        (∀ t, (2 : Int)^j ∣ integralSpecialization z t) ∧
        ¬ (2 : Int)^j ∣ canonicalCoordinate (mirrorWord b.word) z := by
  rw [not_canonicalLowerBoundaryModTwoPower_iff_mirror_cocycle b knot cutoff j]
  exact ⟨fun ⟨z,high,diff,detect⟩ => ⟨z,high,diff,fun h => detect ((dvd_canonical_mirror_pair_iff b knot j z diff).mpr h)⟩,
    fun ⟨z,high,diff,detect⟩ => ⟨z,high,diff,fun h => detect ((dvd_canonical_mirror_pair_iff b knot j z diff).mp h)⟩⟩

private theorem mirror_witness_nonboundary (b : Braid) (knot : IsKnot b) (cutoff : Int) (e : Nat)
    (divisible : ∀ z : State (mirrorWord b.word) → Int, integralSupportedAbove cutoff z →
      (∀ t, (2 : Int)^e ∣ integralSpecialization z t) →
      (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) z)
    (z : State (mirrorWord b.word) → Int) (high : integralSupportedAbove cutoff z)
    (modular : ∀ t, (2 : Int)^(e+1) ∣ integralSpecialization z t)
    (detects : ¬ (2 : Int)^(e+1) ∣ canonicalCoordinate (mirrorWord b.word) z) :
    ¬ Pivot.BoundsAbove (BarNatanConjugation.monomialComplex (mirrorWord b.word))
      (fun t => t.bidegree.2) cutoff (ReducedScalars.modTwo z) := by
  intro boundary
  obtain ⟨v,vHigh,u,_,equation⟩ :=
    (modTwo_bounds_above_iff_divisible_by_two (mirror b) ((mirror_knot b).mpr knot) cutoff high).mp boundary
  change State (mirrorWord b.word) → Int at v u
  change integralSpecialization u = fun t => z t - 2 * v t at equation
  have dv := integralSpecialization_square u
  rw [equation,integralSpecialization_difference,integralSpecialization_scale] at dv
  have vModular (t : State (mirrorWord b.word)) : (2 : Int)^e ∣ integralSpecialization v t := by
    obtain ⟨k,eq⟩ := modular t
    have d := congrFun dv t
    change integralSpecialization z t - 2 * integralSpecialization v t = 0 at d
    have same : 2 * integralSpecialization v t = 2 * ((2 : Int)^e * k) := by
      rw [Int.pow_succ,Int.mul_comm ((2 : Int)^e) 2,Int.mul_assoc] at eq
      omega
    exact ⟨k,(Int.mul_eq_mul_left_iff (by decide : (2 : Int) ≠ 0)).mp same⟩
  have value := canonicalCoordinate_integralSpecialization (mirrorWord b.word) u
  rw [equation] at value
  have same : canonicalCoordinate (mirrorWord b.word) z = 2 * canonicalCoordinate (mirrorWord b.word) v := by
    simp only [canonicalCoordinate,Int.sub_mul,sum_sub_map,Int.mul_assoc,mul_sum_map] at value ⊢
    omega
  obtain ⟨k,hk⟩ := divisible v vHigh vModular
  exact detects ⟨k,by rw [same,hk,Int.pow_succ,Int.mul_comm ((2 : Int)^e) 2,Int.mul_assoc]⟩

/-- The finite lower threshold is the first power-of-two valuation
detected in the complementary mirror filtration. -/
theorem mirror_coordinate_valuation_of_lowerThreshold (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (e : Nat) (threshold : canonicalLowerCongruenceThreshold b cutoff = some e) :
    (∀ z : State (mirrorWord b.word) → Int, integralSupportedAbove (1-cutoff) z →
      (∀ t, (2 : Int)^e ∣ integralSpecialization z t) →
      (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) z) ∧
    ∃ z : State (mirrorWord b.word) → Int, integralSupportedAbove (1-cutoff) z ∧
      (∀ t, t.bidegree.1 ≠ 0 → z t = 0) ∧
      (∀ t, (2 : Int)^(e+1) ∣ integralSpecialization z t) ∧
      (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) z ∧
      (¬ (2 : Int)^(e+1) ∣ canonicalCoordinate (mirrorWord b.word) z) ∧
      ¬ Pivot.BoundsAbove (BarNatanConjugation.monomialComplex (mirrorWord b.word))
        (fun t => t.bidegree.2) (1-cutoff) (ReducedScalars.modTwo z) := by
  obtain ⟨soluble,obstruction⟩ :=
    (canonicalLowerCongruenceThreshold_eq_some_iff b knot cutoff e).mp threshold
  have divisible (z : State (mirrorWord b.word) → Int) (high : integralSupportedAbove (1-cutoff) z)
      (modular : ∀ t, (2 : Int)^e ∣ integralSpecialization z t) :
      (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) z := by
    apply Classical.byContradiction
    intro detects
    exact (not_canonicalLowerBoundaryModTwoPower_iff_mirror_coordinate b knot cutoff e).mpr
      ⟨z,high,modular,detects⟩ soluble
  obtain ⟨z,high,modular,detects⟩ :=
    (not_canonicalLowerBoundaryModTwoPower_iff_mirror_coordinate b knot cutoff (e+1)).mp obstruction
  let y := projectHomological 0 z
  have homogeneous (t : State (mirrorWord b.word)) (outside : t.bidegree.1 ≠ 0) : y t = 0 :=
    ite_eq_right outside
  have highY : integralSupportedAbove (1-cutoff) y :=
    fun t ht => by simp [y,projectHomological,high t ht]
  have coordinate : canonicalCoordinate (mirrorWord b.word) y = canonicalCoordinate (mirrorWord b.word) z :=
    canonicalCoordinate_projectHomological z
  have closedY (t : State (mirrorWord b.word)) : (2 : Int)^(e+1) ∣ integralSpecialization y t := by
    rw [show y = projectHomological 0 z from rfl,integralSpecialization_projectHomological]
    by_cases h : t.bidegree.1 = 1
    · simpa only [projectHomological,Int.zero_add,h,ite_true] using modular t
    · simp [projectHomological,h]
  have previous (t : State (mirrorWord b.word)) : (2 : Int)^e ∣ integralSpecialization y t :=
    Int.dvd_trans ⟨2,Int.pow_succ ..⟩ (closedY t)
  have detectsY : ¬ (2 : Int)^(e+1) ∣ canonicalCoordinate (mirrorWord b.word) y :=
    fun eq => detects (coordinate ▸ eq)
  exact ⟨divisible,y,highY,homogeneous,closedY,divisible y highY previous,detectsY,
    mirror_witness_nonboundary b knot (1-cutoff) e divisible y highY closedY detectsY⟩

/-- For the positive width-four discrepancy, the two-primary upper
cohomology order is detected by the mirror canonical coordinate at
quantum cutoff zero. -/
theorem positive_upper_order_detected_by_mirror_coordinate (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ (e : Nat) (g : State b.word → Int), 0 < e ∧
      IntegralUpperCycleInDegree 2 1 g ∧
      (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^e ∣ m) ∧
      (∀ z : State (mirrorWord b.word) → Int, integralSupportedAbove 0 z →
        (∀ t, (2 : Int)^e ∣ integralSpecialization z t) →
        (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) z) ∧
      ∃ z : State (mirrorWord b.word) → Int, integralSupportedAbove 0 z ∧
        (∀ t, t.bidegree.1 ≠ 0 → z t = 0) ∧
        (∀ t, (2 : Int)^(e+1) ∣ integralSpecialization z t) ∧
        (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) z ∧
        (¬ (2 : Int)^(e+1) ∣ canonicalCoordinate (mirrorWord b.word) z) ∧
      ¬ Pivot.BoundsAbove (BarNatanConjugation.monomialComplex (mirrorWord b.word))
        (fun t => t.bidegree.2) 0 (ReducedScalars.modTwo z) := by
  obtain ⟨e,g,threshold,positive,cycle,period⟩ :=
    positive_upper_order_of_congruenceThreshold b knot unit table ten binary rational
  obtain ⟨divisible,z,high,degree,modular,valuation,detects,nonboundary⟩ :=
    mirror_coordinate_valuation_of_lowerThreshold b knot 2 e threshold
  refine ⟨e,g,positive,cycle,period,?_,z,?_,degree,modular,valuation,detects,?_⟩
  · intro y highY eq
    exact divisible y (fun t ht => highY t (by omega)) eq
  · intro t ht
    have even := Reduction.state_quantum_even (mirror b) ((mirror_knot b).mpr knot) t
    change t.bidegree.2 % 2 = 0 at even
    change t.bidegree.2 < 0 at ht
    exact high t (by omega)
  · rintro ⟨v,vHigh,vBounds⟩
    exact nonboundary ⟨v,fun t ht => vHigh t (by omega),vBounds⟩

end Jones.Khovanov.RationalBarNatan
