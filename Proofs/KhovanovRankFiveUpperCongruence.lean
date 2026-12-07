import Proofs.KhovanovRankFiveTwoPrimaryUpperCut

/-! The two-primary order of the exceptional upper cut is read by
the canonical class modulo successive powers of two. -/

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State)
open IntegralIdempotents (canonicalCoordinate canonicalCoordinate_modTwo canonicalCoordinate_integralSpecialization)
open UnreducedCube (parity parity_mul parity_add)
open BarNatanConjugation (monomialComplex)
open Pivot (Above BoundsAbove supportedIn add scale zero)

/-- The upper cut has an integral cochain with odd canonical
coefficient whose differential vanishes modulo (2^j). -/
def canonicalAboveModTwoPower (b : Braid) (cutoff : Int) (j : Nat) : Prop :=
  ∃ v : State b.word → Int, integralSupportedAbove cutoff v ∧
    parity (canonicalCoordinate b.word v) = true ∧
    ∀ t, (2 : Int)^j ∣ integralSpecialization v t

/-- The first modular test is the ordinary mod-two canonical
filtration test. -/
theorem canonicalAboveModTwoPower_one_iff (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    canonicalAboveModTwoPower b cutoff 1 ↔ Reduction.canonicalClassAbove b cutoff := by
  constructor
  · rintro ⟨v,vHigh,odd,divides⟩
    have cycle : (monomialComplex b.word).d (ReducedScalars.modTwo v) = zero := by
      rw [← modTwo_integralSpecialization]
      funext t
      change parity (integralSpecialization v t) = false
      have even : integralSpecialization v t % 2 = 0 := Int.dvd_iff_emod_eq_zero.mp (divides t)
      simp [parity,even]
    let z : (monomialComplex b.word).Cycle := ⟨ReducedScalars.modTwo v,cycle⟩
    have coeff := odd
    rw [canonicalCoordinate_modTwo] at coeff
    change BarNatanConjugation.monomialCoefficient b (Quotient.mk _ z) = true at coeff
    refine ⟨z,fun t ht => by change parity (v t) = false; rw [vHigh t ht]; rfl,?_⟩
    rw [← coeff]
    exact (BarNatanConjugation.monomialClass_coefficient b knot _).symm
  · rintro ⟨z,zHigh,rep⟩
    let v := ReducedScalars.binaryLift z.val
    refine ⟨v,fun t below => by simp [v,ReducedScalars.binaryLift,zHigh t below],?_,?_⟩
    · rw [canonicalCoordinate_modTwo,show v = ReducedScalars.binaryLift z.val from rfl,ReducedScalars.modTwo_binaryLift]
      change BarNatanConjugation.monomialCoefficient b (Quotient.mk _ z) = true
      rw [rep,BarNatanConjugation.monomialCoefficient_class]
    · have h : ReducedScalars.modTwo (integralSpecialization v) = zero := by
        rw [modTwo_integralSpecialization,show v = ReducedScalars.binaryLift z.val from rfl,
          ReducedScalars.modTwo_binaryLift,z.property]
      intro t
      apply Int.dvd_iff_emod_eq_zero.mpr
      have atT := congrFun h t
      change parity (integralSpecialization v t) = false at atT
      have zeroOrOne : integralSpecialization v t % 2 = 0 ∨ integralSpecialization v t % 2 = 1 := by omega
      rcases zeroOrOne with even | odd
      · exact even
      · rw [parity,odd] at atT
        contradiction

private theorem modTwo_sub_twoPower (b : Braid) (j : Nat) (v w : State b.word → Int) :
    ReducedScalars.modTwo (fun t => v t - (2 : Int)^(j+1) * w t) = ReducedScalars.modTwo v := by
  rw [modTwo_difference]
  funext t
  change (parity (v t) ^^ parity ((2 : Int)^(j+1) * w t)) = parity (v t)
  rw [Int.pow_succ,Int.mul_assoc,parity_mul,parity_mul,
    show parity (2 : Int) = false by decide,Bool.false_and,Bool.and_false,Bool.xor_false]

private theorem parity_canonical_sub_twoPower (b : Braid) (j : Nat) (v w : State b.word → Int) :
    parity (canonicalCoordinate b.word (fun t => v t - (2 : Int)^(j+1) * w t)) =
      parity (canonicalCoordinate b.word v) := by
  rw [canonicalCoordinate_modTwo,modTwo_sub_twoPower,← canonicalCoordinate_modTwo]

/-- A modular canonical cochain above a rationally excluded cut
gives a class of exact order (2^(j+1)) in homological degree one. -/
theorem upper_torsion_of_canonicalAboveModTwoPower (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) (below : ¬ rationalCanonicalClassAbove b cutoff)
    (above : canonicalAboveModTwoPower b cutoff (j+1)) :
    ∃ u : State b.word → Int, IntegralUpperCycleInDegree cutoff 1 u ∧
      IntegralBoundsAbove cutoff (fun t => (2 : Int)^(j+1) * u t) ∧
      ¬ IntegralBoundsAbove cutoff (fun t => (2 : Int)^j * u t) := by
  obtain ⟨v,vHigh,vOdd,vDiv⟩ := above
  let z := projectHomological 0 v
  have zHigh : integralSupportedAbove cutoff z := by
    intro t ht
    simp [z,projectHomological,vHigh t ht]
  have zOdd : parity (canonicalCoordinate b.word z) = true := by
    rw [show z = projectHomological 0 v from rfl,canonicalCoordinate_projectHomological]
    exact vOdd
  let m := (2 : Int)^(j+1)
  have mNonzero : m ≠ 0 := Int.pow_ne_zero (by decide)
  have zDiv (t : State b.word) : m ∣ integralSpecialization z t := by
    rw [show z = projectHomological 0 v from rfl,integralSpecialization_projectHomological]
    by_cases same : t.bidegree.1 = 1
    · simpa only [projectHomological, Int.zero_add, same, ite_true] using vDiv t
    · simp [projectHomological,same]
  let u (t : State b.word) := integralSpecialization z t / m
  have multiple : integralSpecialization z = fun t => m * u t :=
    funext fun t => (Int.mul_ediv_cancel' (zDiv t)).symm
  have vanish (t : State b.word) (hz : integralSpecialization z t = 0) : u t = 0 :=
    (Int.mul_eq_zero.mp ((congrFun multiple t).symm.trans hz)).resolve_left mNonzero
  have uHigh : integralSupportedAbove cutoff u :=
    fun t ht => vanish t (integral_preserves_quantum b knot cutoff z zHigh t ht)
  have uDegree (t : State b.word) (off : t.bidegree.1 ≠ 1) : u t = 0 := by
    apply vanish
    rw [show z = projectHomological 0 v from rfl,integralSpecialization_projectHomological]
    exact ite_eq_right off
  have closed : integralSpecialization u = fun _ => 0 := by
    have comp := integralSpecialization_square z
    rw [multiple,integralSpecialization_scale] at comp
    funext t
    exact (Int.mul_eq_zero.mp (congrFun comp t)).resolve_left mNonzero
  refine ⟨u,⟨uHigh,uDegree,closed⟩,⟨z,zHigh,multiple⟩,?_⟩
  rintro ⟨w,wHigh,bounds⟩
  let lifted (t : State b.word) := z t - 2 * w t
  have high : integralSupportedAbove cutoff lifted := by
    intro t ht
    simp [lifted,zHigh t ht,wHigh t ht]
  have liftClosed : integralSpecialization lifted = fun _ => 0 := by
    rw [show lifted = (fun t => z t - 2 * w t) from rfl,integralSpecialization_difference,
      integralSpecialization_scale,multiple,bounds]
    funext t
    change (2 : Int)^(j+1) * u t - 2 * ((2 : Int)^j * u t) = 0
    rw [Int.pow_succ,Int.mul_comm ((2 : Int)^j) 2,Int.mul_assoc,Int.sub_self]
  have liftOdd : parity (canonicalCoordinate b.word lifted) = true :=
    (parity_canonical_sub_twoPower b 0 z w).trans zOdd
  exact below (rationalClassAbove_of_odd_integral_cycle b cutoff lifted liftClosed high liftOdd)

private theorem canonicalCoordinate_subtract {n : Nat} {word : BraidWord n} (v w : State word → Int) :
    canonicalCoordinate word (fun t => v t - w t) = canonicalCoordinate word v - canonicalCoordinate word w := by
  simp only [canonicalCoordinate,Int.sub_mul,BasepointSaddle.sum_sub_map]

private theorem even_canonical_of_binary_boundary (b : Braid) (v : State b.word → Int)
    (bounds : ∃ w, (monomialComplex b.word).d w = ReducedScalars.modTwo v) :
    parity (canonicalCoordinate b.word v) = false := by
  obtain ⟨w,boundary⟩ := bounds
  let lift := ReducedScalars.binaryLift w
  have equal : ReducedScalars.modTwo (integralSpecialization lift) = ReducedScalars.modTwo v := by
    rw [modTwo_integralSpecialization,show lift = ReducedScalars.binaryLift w from rfl,
      ReducedScalars.modTwo_binaryLift,boundary]
  rw [canonicalCoordinate_modTwo,← equal,← canonicalCoordinate_modTwo,canonicalCoordinate_integralSpecialization]
  rfl

private theorem canonical_parity_of_related (b : Braid) (v w : State b.word → Int)
    (bounds : ∃ x, (monomialComplex b.word).d x = add (ReducedScalars.modTwo v) (ReducedScalars.modTwo w)) :
    parity (canonicalCoordinate b.word v) = parity (canonicalCoordinate b.word w) := by
  obtain ⟨x,boundary⟩ := bounds
  have even := even_canonical_of_binary_boundary b (fun t => v t - w t) ⟨x,by rw [modTwo_difference,boundary]⟩
  rw [canonicalCoordinate_subtract,Int.sub_eq_add_neg,← Int.neg_one_mul (canonicalCoordinate b.word w),
    parity_add,parity_mul,show parity (-1 : Int) = true by decide,Bool.true_and] at even
  generalize parity (canonicalCoordinate b.word v) = a at even ⊢
  generalize parity (canonicalCoordinate b.word w) = a' at even ⊢
  cases a <;> cases a' <;> simp_all

private theorem positive_preimage_odd (b : Braid) (basis : Reduction.PositiveBinaryUpperBasis b)
    {v₀ v : State b.word → Int}
    (v₀Odd : parity (canonicalCoordinate b.word v₀) = true)
    (v₀High : Above (fun t => t.bidegree.2) 2 (ReducedScalars.modTwo v₀))
    (v₀Degree : supportedIn (fun t => t.bidegree.1) 0 (ReducedScalars.modTwo v₀))
    (v₀Closed : (monomialComplex b.word).d (ReducedScalars.modTwo v₀) = zero)
    (vHigh : Above (fun t => t.bidegree.2) 2 (ReducedScalars.modTwo v))
    (vDegree : supportedIn (fun t => t.bidegree.1) 0 (ReducedScalars.modTwo v))
    (vClosed : (monomialComplex b.word).d (ReducedScalars.modTwo v) = zero)
    (vNonboundary : ¬ BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) 2 (ReducedScalars.modTwo v)) :
    parity (canonicalCoordinate b.word v) = true := by
  let D := monomialComplex b.word
  let grade (t : State b.word) := t.bidegree.2
  have relates (x : Pivot.Vector (State b.word))
      (high : Above grade 2 x) (degree : supportedIn (fun t => t.bidegree.1) 0 x) (closed : D.d x = zero)
      (nonboundary : ¬ BoundsAbove D grade 2 x) :
      BoundsAbove D grade 2 (add x basis.degreeZero.val) := by
    obtain ⟨a,a',_,same,related⟩ := basis.spans high degree closed
    rw [same (by decide),Pivot.scale_false,Pivot.add_zero] at related
    cases a with
    | false =>
      rw [Pivot.scale_false,Pivot.add_zero] at related
      exact (nonboundary related).elim
    | true => exact related
  have v₀Nonboundary : ¬ BoundsAbove D grade 2 (ReducedScalars.modTwo v₀) := by
    rintro ⟨w,_,hw⟩
    exact Bool.false_ne_true ((even_canonical_of_binary_boundary b v₀ ⟨w,hw⟩).symm.trans v₀Odd)
  obtain ⟨w,_,hw⟩ := relates _ vHigh vDegree vClosed vNonboundary
  obtain ⟨x,_,hx⟩ := relates _ v₀High v₀Degree v₀Closed v₀Nonboundary
  have parityEq : parity (canonicalCoordinate b.word v) = parity (canonicalCoordinate b.word v₀) := by
    apply canonical_parity_of_related
    refine ⟨add w x,?_⟩
    rw [D.map_add,hw,hx]
    funext t
    change ((ReducedScalars.modTwo v t ^^ basis.degreeZero.val t) ^^
      (ReducedScalars.modTwo v₀ t ^^ basis.degreeZero.val t)) =
        (ReducedScalars.modTwo v t ^^ ReducedScalars.modTwo v₀ t)
    simp [Bool.xor_left_comm,Bool.xor_comm]
  exact parityEq.trans v₀Odd

private theorem twoPower_dvd_twoPower (j k : Nat) :
    (2 : Int)^j ∣ (2 : Int)^k ↔ j ≤ k := by
  have eq := Int.natCast_dvd_natCast (m := (2 : Nat)^j) (n := (2 : Nat)^k)
  have castTwo : ((2 : Nat) : Int) = 2 := rfl
  exact (by simpa only [Int.natCast_pow,castTwo] using eq :
    (2 : Int)^j ∣ (2 : Int)^k ↔ (2 : Nat)^j ∣ (2 : Nat)^k).trans
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : Nat)))

/-- In the positive exceptional cut, the canonical class survives
modulo exactly the powers of two up to the order of the cyclic
two-primary group. -/
theorem positive_upper_canonical_modTwoPower_profile (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ (k : Nat) (g : State b.word → Int),
      IntegralUpperCycleInDegree 2 1 g ∧
      (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^(k+1) ∣ m) ∧
      ∀ j, canonicalAboveModTwoPower b 2 j ↔ j ≤ k+1 := by
  obtain ⟨k,g,gCycle,killed,period,spans⟩ := positive_upper_two_primary_cyclic b knot unit table ten binary rational
  have below : ¬ rationalCanonicalClassAbove b 2 := by
    intro high
    have le := (rationalCanonicalClassAbove_iff b knot 2).mp high
    omega
  have survives : ¬ IntegralBoundsAbove 2 (fun t => (2 : Int)^k * g t) := by
    intro bounds
    have impossible := (twoPower_dvd_twoPower _ _).mp ((period _).mp bounds)
    omega
  have twice : IntegralBoundsAbove 2 (fun t => 2 * ((2 : Int)^k * g t)) := by
    simpa only [Int.pow_succ,← Int.mul_assoc,Int.mul_comm 2 ((2 : Int)^k)] using killed
  obtain ⟨w,wHigh,wTwice⟩ := twice
  obtain ⟨v,vHigh,vDegree,vTwice⟩ := exists_homogeneous_upper_double_preimage (p := 0)
    wHigh (fun t off => (gCycle.mul ((2 : Int)^k)).2.1 t (by omega)) wTwice
  have vNonboundary : ¬ BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) 2 (ReducedScalars.modTwo v) := by
    intro bounds
    exact survives (integral_bounds_of_binary_preimage b knot 2 vHigh vTwice bounds)
  obtain ⟨_,v₀,_,v₀High,_,v₀Degree,v₀Odd,_,v₀Twice,_,_⟩ :=
    upper_order_two_of_modTwo_above_rational b knot 2 ((binary 2).mpr (Int.le_refl _)) below
  obtain ⟨basis⟩ := Reduction.positive_binary_upper_basis b knot table ten binary
  obtain ⟨v₀Above,v₀Graded,v₀Closed⟩ := modTwo_upper_cycle_of_double b 2 0 v₀High v₀Degree v₀Twice
  obtain ⟨vAbove,vGraded,vClosed⟩ := modTwo_upper_cycle_of_double b 2 0 vHigh vDegree vTwice
  have vOdd := positive_preimage_odd b basis v₀Odd v₀Above v₀Graded v₀Closed vAbove vGraded vClosed vNonboundary
  refine ⟨k,g,gCycle,period,fun j => ?_⟩
  constructor
  · intro high
    cases j with
    | zero => omega
    | succ j =>
      apply Nat.le_of_not_gt
      intro larger
      obtain ⟨u,cycle,uBound,uSurvives⟩ := upper_torsion_of_canonicalAboveModTwoPower b knot 2 j below high
      obtain ⟨a,span⟩ := spans u cycle ⟨j+1,uBound⟩
      have killsGenerator := killed.mul a
      have scaled := (span.mul ((2 : Int)^(k+1))).add killsGenerator
      have eq : (fun t => (2 : Int)^(k+1) * (u t - a * g t) + a * ((2 : Int)^(k+1) * g t)) =
          fun t => (2 : Int)^(k+1) * u t := by
        funext t
        rw [Int.mul_sub, show a * ((2 : Int)^(k+1) * g t) = (2 : Int)^(k+1) * (a * g t) from by ac_rfl,
          Int.sub_add_cancel]
      have smaller : IntegralBoundsAbove 2 (fun t => (2 : Int)^(k+1) * u t) := eq ▸ scaled
      have bigger := smaller.mul ((2 : Int)^(j-(k+1)))
      exact uSurvives (by simpa only [← Int.mul_assoc,← Int.pow_add,show j-(k+1)+(k+1) = j from by omega] using bigger)
  · intro le
    refine ⟨v,vHigh,vOdd,fun t => ?_⟩
    exact Int.dvd_trans ((twoPower_dvd_twoPower _ _).mpr le)
      ⟨g t,by rw [show integralSpecialization v t = 2 * ((2 : Int)^k * g t) from congrFun vTwice t,
        Int.pow_succ, Int.mul_comm ((2 : Int)^k) 2, Int.mul_assoc]⟩

open IntegralIdempotents (canonicalVector canonicalCoordinate_canonicalVector integralSpecialization_canonicalVector)

private theorem canonicalAboveModTwoPower_iff_integral_cycle (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) :
    canonicalAboveModTwoPower b cutoff (j+1) ↔
      ∃ z : State b.word → Int, integralSpecialization z = (fun _ => 0) ∧
        parity (canonicalCoordinate b.word z) = true ∧
        ∀ t, t.bidegree.2 < cutoff → (2 : Int)^(j+1) ∣ z t := by
  let m := (2 : Int)^(j+1)
  constructor
  · rintro ⟨v,high,odd,divides⟩
    let u (t : State b.word) := integralSpecialization v t / m
    have multiple : integralSpecialization v = fun t => m * u t :=
      funext fun t => (Int.mul_ediv_cancel' (divides t)).symm
    obtain ⟨w,hw⟩ := IntegralRank.SaturatedAtTwo.power (integralSpecialization_saturatedAtTwo b knot) (j+1) u v multiple
    let z (t : State b.word) := v t - m * w t
    refine ⟨z,?_,(parity_canonical_sub_twoPower b j v w).trans odd,?_⟩
    · rw [show z = (fun t => v t - m * w t) from rfl,integralSpecialization_difference,
        integralSpecialization_scale,multiple,hw]
      funext t
      exact Int.sub_self _
    · intro t ht
      refine ⟨-w t,?_⟩
      change z t = m * (-w t)
      simp [z,high t ht,Int.mul_neg]
  · rintro ⟨z,closed,odd,divides⟩
    let low (t : State b.word) := if t.bidegree.2 < cutoff then z t / m else 0
    let v (t : State b.word) := z t - m * low t
    refine ⟨v,?_,(parity_canonical_sub_twoPower b j z low).trans odd,?_⟩
    · intro t ht
      change z t - m * (if t.bidegree.2 < cutoff then z t / m else 0) = 0
      rw [ite_eq_left ht,Int.mul_ediv_cancel' (divides t ht),Int.sub_self]
    · intro t
      rw [show v = (fun t => z t - m * low t) from rfl,integralSpecialization_difference,
        integralSpecialization_scale,closed]
      exact ⟨-integralSpecialization low t,by simp [m,Int.mul_neg]⟩

private theorem odd_inverse_twoPower (a : Int) (odd : parity a = true) (j : Nat) :
    ∃ s : Int, (2 : Int)^j ∣ 1 - s*a := by
  have aOdd : a % 2 = 1 := beq_iff_eq.mp odd
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨s,t,ht⟩ := ih
    let m := (2 : Int)^j
    let r := (1-a)/2
    have even : 1-a = 2*r := by
      change 1-a = 2*((1-a)/2)
      omega
    refine ⟨s+m*t,t*r,?_⟩
    calc
      1-(s+m*t)*a = (1-s*a) - (m*t)*a := by rw [Int.add_mul,Int.sub_sub]
      _ = (m*t)*(1-a) := by rw [ht,Int.mul_sub,Int.mul_one]
      _ = (2 : Int)^(j+1)*(t*r) := by
        rw [even,Int.pow_succ]
        dsimp only [m]
        ac_rfl

/-- The fixed integral canonical cycle is a boundary modulo (2^j)
in the quotient below the cutoff. -/
def canonicalLowerBoundaryModTwoPower (b : Braid) (cutoff : Int) (j : Nat) : Prop :=
  ∃ w : State b.word → Int, ∀ t, t.bidegree.2 < cutoff →
    (2 : Int)^j ∣ canonicalVector b.word t - integralSpecialization w t

/-- Testing a canonical representative in the upper cut modulo a
positive power of two is equivalent to solving the congruence for
the fixed canonical vector in the lower quotient. -/
theorem canonicalAboveModTwoPower_iff_lowerBoundary (b : Braid) (knot : IsKnot b)
    (cutoff : Int) (j : Nat) :
    canonicalAboveModTwoPower b cutoff (j+1) ↔ canonicalLowerBoundaryModTwoPower b cutoff (j+1) := by
  rw [canonicalAboveModTwoPower_iff_integral_cycle b knot cutoff j]
  constructor
  · rintro ⟨z,closed,odd,low⟩
    obtain ⟨a,aOdd,w,hw⟩ := integral_canonical_difference_odd_boundary b knot z closed
    let c := canonicalVector b.word
    let q := a * canonicalCoordinate b.word z
    have qOdd : parity q = true := by
      change parity (a * canonicalCoordinate b.word z) = true
      rw [parity_mul,aOdd,odd]
      rfl
    obtain ⟨s,inverse⟩ := odd_inverse_twoPower q qOdd (j+1)
    refine ⟨fun t => (-s) * w t,fun t ht => ?_⟩
    have atT := congrFun hw t
    have rewriteValue :
        c t - integralSpecialization (fun t => (-s) * w t) t = (1-s*q) * c t + (s*a) * z t := by
      rw [integralSpecialization_scale]
      change c t - (-s) * integralSpecialization w t = _
      rw [atT,Int.neg_mul,Int.sub_eq_add_neg,Int.neg_neg,← Int.mul_assoc,Int.mul_sub,Int.sub_mul,Int.one_mul]
      have commute : (s*a) * (canonicalCoordinate b.word z * c t) = (s*q) * c t := by
        dsimp only [q]
        ac_rfl
      rw [commute]
      omega
    change (2 : Int)^(j+1) ∣ c t - integralSpecialization (fun t => (-s) * w t) t
    rw [rewriteValue]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left inverse) (Int.dvd_mul_of_dvd_right (low t ht))
  · rintro ⟨w,low⟩
    let z (t : State b.word) := canonicalVector b.word t - integralSpecialization w t
    refine ⟨z,?_,?_,low⟩
    · rw [show z = (fun t => canonicalVector b.word t - integralSpecialization w t) from rfl,
        integralSpecialization_difference,integralSpecialization_canonicalVector,integralSpecialization_square]
      rfl
    · rw [show z = (fun t => canonicalVector b.word t - integralSpecialization w t) from rfl,
        canonicalCoordinate_subtract,canonicalCoordinate_canonicalVector,
        canonicalCoordinate_integralSpecialization]
      decide

/-- The exponent of the cyclic two-primary upper cohomology is
also the largest exponent for which the integral canonical cycle
bounds in the lower quotient modulo that power of two. -/
theorem positive_upper_canonical_lower_congruence_profile (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ (k : Nat) (g : State b.word → Int),
      IntegralUpperCycleInDegree 2 1 g ∧
      (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^(k+1) ∣ m) ∧
      ∀ j, canonicalLowerBoundaryModTwoPower b 2 j ↔ j ≤ k+1 := by
  obtain ⟨k,g,cycle,period,profile⟩ :=
    positive_upper_canonical_modTwoPower_profile b knot unit table ten binary rational
  refine ⟨k,g,cycle,period,fun j => ?_⟩
  cases j with
  | zero =>
    constructor
    · intro _
      omega
    · intro _
      exact ⟨fun _ => 0,fun _ _ => by simp⟩
  | succ j =>
    exact (canonicalAboveModTwoPower_iff_lowerBoundary b knot 2 j).symm.trans (profile (j+1))

end Jones.Khovanov.RationalBarNatan
