import Proofs.KhovanovMirrorCongruenceObstruction

/-! A modular upper cocycle lifts inside the cut when binary upper
homology vanishes in the following degree. This gives an integral
mirror witness in the exceptional width-four case. -/

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State)
open MirrorCube
open Pivot (Above BoundsAbove supportedIn zero)
open Reduction (braidNormalForm braidFilteredModel homologyDegrees)
open IntegralIdempotents (canonicalCoordinate)
open BasepointSaddle (mul_sum_map sum_add_map)
open UnreducedCube (parity parity_add parity_mul)

/-- If ordinary homology has no bidegrees of the chosen homological
degree above the cutoff, binary Bar–Natan homology in that degree
vanishes in the upper cut. -/
theorem binary_upper_acyclic_degree_of_no_ordinary_support (b : Braid) (cutoff degree : Int)
    (absent : ∀ q, cutoff ≤ q → (degree,q) ∉ homologyDegrees b) :
    BinaryUpperAcyclicInDegree b cutoff degree := by
  intro v high graded closed
  let c := (braidNormalForm b).terminal
  let model := braidFilteredModel b
  have lowerHigh := model.lower_above high
  have lowerGraded := model.lower_degree graded
  have lowerZero : model.lowerVector v = zero := by
    funext t
    by_cases same : (c.degree t).1 = degree
    · have mem : (degree,(c.degree t).2) ∈ homologyDegrees b := by
        have listed : c.degree t ∈ homologyDegrees b := List.mem_map_of_mem (c.complete t)
        rw [← show c.degree t = (degree,(c.degree t).2) from Prod.ext same rfl]
        exact listed
      have low : (c.degree t).2 < cutoff := Int.lt_of_not_ge (fun ge => absent _ ge mem)
      exact lowerHigh t low
    · exact lowerGraded t same
  apply model.bounds_above_of_lower high closed
  exact ⟨zero,fun _ _ => rfl,model.transferred.map_zero.trans lowerZero.symm⟩

/-- Absence of binary upper homology in the following degree lets a
homogeneous modular cocycle lift to an integral cocycle in the cut. -/
theorem integral_upper_cycle_lift_modTwoPower (b : Braid) (knot : IsKnot b)
    (cutoff degree : Int) (j : Nat) (acyclic : BinaryUpperAcyclicInDegree b cutoff (degree+1))
    (z : State b.word → Int) (high : integralSupportedAbove cutoff z)
    (graded : ∀ t, t.bidegree.1 ≠ degree → z t = 0)
    (modular : ∀ t, (2 : Int)^j ∣ integralSpecialization z t) :
    ∃ y : State b.word → Int, IntegralUpperCycleInDegree cutoff degree y ∧
      ∃ w : State b.word → Int, integralSupportedAbove cutoff w ∧
        z = fun t => y t + (2 : Int)^j * w t := by
  let m := (2 : Int)^j
  let u (t : State b.word) := integralSpecialization z t / m
  have multiple : integralSpecialization z = fun t => m * u t :=
    funext fun t => (Int.mul_ediv_cancel' (modular t)).symm
  have uHigh : integralSupportedAbove cutoff u := by
    intro t ht
    simp [u,integral_preserves_quantum b knot cutoff z high t ht]
  have zProjected : projectHomological degree z = z := by
    funext t
    by_cases eq : t.bidegree.1 = degree <;> simp [projectHomological,eq,graded]
  have uGraded (t : State b.word) (off : t.bidegree.1 ≠ degree+1) : u t = 0 := by
    have d := congrFun (integralSpecialization_projectHomological degree z) t
    rw [zProjected] at d
    simp only [projectHomological,ite_eq_right off] at d
    simp [u,d]
  have closedU : integralSpecialization u = fun _ => 0 := by
    have square := integralSpecialization_square z
    rw [multiple,integralSpecialization_scale] at square
    funext t
    exact (Int.mul_eq_zero.mp (congrFun square t)).resolve_left (Int.pow_ne_zero (by decide))
  obtain ⟨v,vHigh,vEq⟩ :=
    integral_boundsAbove_of_power_of_binary_acyclic_degree b knot cutoff (degree+1) acyclic
      ⟨uHigh,uGraded,closedU⟩ j ⟨z,high,multiple⟩
  let w := projectHomological degree v
  have wHigh : integralSupportedAbove cutoff w := by
    intro t ht
    simp [w,projectHomological,vHigh t ht]
  have wEq : integralSpecialization w = u := by
    rw [show w = projectHomological degree v from rfl,integralSpecialization_projectHomological,vEq]
    funext t
    by_cases same : t.bidegree.1 = degree+1 <;> simp [projectHomological,same,uGraded]
  let y (t : State b.word) := z t - m * w t
  refine ⟨y,⟨?_,?_,?_⟩,w,wHigh,?_⟩
  · intro t ht
    simp [y,high t ht,wHigh t ht]
  · intro t off
    simp [y,graded t off,w,projectHomological,off]
  · change integralSpecialization (fun t => z t - m * w t) = _
    rw [integralSpecialization_difference,integralSpecialization_scale,multiple,wEq]
    funext t
    exact Int.sub_self _
  · funext t
    exact (Int.sub_add_cancel ..).symm

/-- Where the next binary upper degree is acyclic, the binary
canonical filtration is realized by odd integral cocycles. -/
theorem integral_oddCycleAbove_iff_binary_of_acyclic_degree_one (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (acyclic : BinaryUpperAcyclicInDegree b cutoff 1) :
    (∃ z : State b.word → Int, IntegralUpperCycleInDegree cutoff 0 z ∧
      parity (canonicalCoordinate b.word z) = true) ↔ Reduction.canonicalClassAbove b cutoff := by
  rw [← canonicalAboveModTwoPower_one_iff b knot cutoff]
  constructor
  · rintro ⟨z,cycle,odd⟩
    exact ⟨z,cycle.1,odd,fun t => by rw [congrFun cycle.2.2 t]; exact Int.dvd_zero _⟩
  · rintro ⟨z,high,odd,modular⟩
    let x := projectHomological 0 z
    have xHigh : integralSupportedAbove cutoff x := fun t ht => by simp [x,projectHomological,high t ht]
    have xDegree (t : State b.word) (off : t.bidegree.1 ≠ 0) : x t = 0 := ite_eq_right off
    have xModular (t : State b.word) : (2 : Int)^1 ∣ integralSpecialization x t := by
      rw [show x = projectHomological 0 z from rfl,integralSpecialization_projectHomological]
      by_cases same : t.bidegree.1 = 1
      · simpa only [projectHomological,Int.zero_add,same,ite_true] using modular t
      · simp [projectHomological,same]
    obtain ⟨y,cycle,w,_,representation⟩ :=
      integral_upper_cycle_lift_modTwoPower b knot cutoff 0 1 acyclic x xHigh xDegree xModular
    have coord : canonicalCoordinate b.word x =
        canonicalCoordinate b.word y + 2 * canonicalCoordinate b.word w := by
      rw [representation]
      simp only [canonicalCoordinate,Int.pow_one,Int.add_mul,sum_add_map,Int.mul_assoc,mul_sum_map]
    have equal : canonicalCoordinate b.word x = canonicalCoordinate b.word z :=
      canonicalCoordinate_projectHomological z
    rw [← equal,coord,parity_add,parity_mul,show parity (2 : Int) = false by decide,
      Bool.false_and,Bool.xor_false] at odd
    exact ⟨y,cycle,odd⟩

private theorem positive_table_mirror_no_degree_one (b : Braid)
    (table : (homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable) :
    ∀ q, (1,q) ∉ homologyDegrees (mirror b) := by
  intro q mem
  have original := (ordinaryMirror_bidegree_mem_iff b ((-1 : Int),-q)).mp (by simpa using mem)
  have noNegative : ∀ x ∈ Reduction.positiveAmbiguousWidthFourTable, x.1 ≠ -1 := by decide +kernel
  exact noNegative _ (table.mem_iff.mp original) rfl

/-- The mirror of the positive width-four discrepancy has odd
integral canonical cocycles exactly at cutoffs at most minus two. -/
theorem positive_table_mirror_odd_integral_level (b : Braid) (knot : IsKnot b)
    (table : (homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (binary : ∀ q, Reduction.canonicalClassAbove b q ↔ q ≤ 2) (cutoff : Int) :
    (∃ z : State (mirrorWord b.word) → Int, IntegralUpperCycleInDegree cutoff 0 z ∧
      parity (canonicalCoordinate (mirrorWord b.word) z) = true) ↔ cutoff ≤ -2 := by
  obtain ⟨q,original,reflected⟩ := canonical_mirror_filtration b knot
  have level : q = 2 := Int.le_antisymm
    ((binary q).mp ((original q).mpr (Int.le_refl q)))
    ((original 2).mp ((binary 2).mpr (Int.le_refl 2)))
  have acyclic := binary_upper_acyclic_degree_of_no_ordinary_support (mirror b) cutoff 1
    (fun q _ => positive_table_mirror_no_degree_one b table q)
  exact (integral_oddCycleAbove_iff_binary_of_acyclic_degree_one (mirror b)
    ((mirror_knot b).mpr knot) cutoff acyclic).trans (level ▸ reflected cutoff)

/-- The order on the positive side of a width-four discrepancy is the
exact two-adic valuation of an integral degree-zero mirror cocycle in
the upper cut at zero. Every such integral cocycle has coordinate
divisible by that order. -/
theorem positive_upper_order_detected_by_integral_mirror_coordinate (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ (e : Nat) (g : State b.word → Int), 0 < e ∧
      IntegralUpperCycleInDegree 2 1 g ∧
      (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^e ∣ m) ∧
      (∀ z : State (mirrorWord b.word) → Int, integralSupportedAbove 0 z →
        integralSpecialization z = (fun _ => 0) → (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) z) ∧
      ∃ z : State (mirrorWord b.word) → Int, IntegralUpperCycleInDegree 0 0 z ∧
        (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) z ∧
        (¬ (2 : Int)^(e+1) ∣ canonicalCoordinate (mirrorWord b.word) z) ∧
        ¬ BoundsAbove (BarNatanConjugation.monomialComplex (mirrorWord b.word))
          (fun t => t.bidegree.2) 0 (ReducedScalars.modTwo z) := by
  obtain ⟨e,g,positive,cycle,period,divisible,z,high,degree,modular,_,detects,nonboundary⟩ :=
    positive_upper_order_detected_by_mirror_coordinate b knot unit table ten binary rational
  have allCycles (v : State (mirrorWord b.word) → Int) (vHigh : integralSupportedAbove 0 v)
      (closed : integralSpecialization v = fun _ => 0) :
      (2 : Int)^e ∣ canonicalCoordinate (mirrorWord b.word) v :=
    divisible v vHigh (fun t => by rw [congrFun closed t]; exact Int.dvd_zero _)
  let mirrorKnot := (mirror_knot b).mpr knot
  have acyclic : BinaryUpperAcyclicInDegree (mirror b) 0 (0+1) :=
    binary_upper_acyclic_degree_of_no_ordinary_support (mirror b) 0 1
      (fun q _ => positive_table_mirror_no_degree_one b table q)
  obtain ⟨y,yCycle,w,_,representation⟩ :=
    integral_upper_cycle_lift_modTwoPower (mirror b) mirrorKnot 0 0 (e+1) acyclic z high degree modular
  change State (mirrorWord b.word) → Int at y w
  have coord : canonicalCoordinate (mirrorWord b.word) z =
      canonicalCoordinate (mirrorWord b.word) y + (2 : Int)^(e+1) * canonicalCoordinate (mirrorWord b.word) w := by
    rw [representation]
    simp only [canonicalCoordinate,Int.add_mul,sum_add_map,Int.mul_assoc,mul_sum_map]
  have paritySame : ReducedScalars.modTwo z = ReducedScalars.modTwo y := by
    rw [representation]
    funext t
    change parity (y t + (2 : Int)^(e+1) * w t) = parity (y t)
    rw [parity_add,parity_mul,Int.pow_succ,parity_mul,
      show parity (2 : Int) = false by decide,Bool.and_false,Bool.false_and,Bool.xor_false]
  refine ⟨e,g,positive,cycle,period,allCycles,y,yCycle,allCycles y yCycle.1 yCycle.2.2,?_,?_⟩
  · intro eq
    exact detects (by rw [coord]; exact Int.dvd_add eq (Int.dvd_mul_right ..))
  · rwa [← paritySame]

end Jones.Khovanov.RationalBarNatan
