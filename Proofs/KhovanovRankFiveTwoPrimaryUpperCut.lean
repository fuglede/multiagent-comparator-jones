import Proofs.KhovanovRankFiveUpperCutTorsion

/-! The two-primary integral cohomology in the exceptional upper cut
is cyclic in degree one. -/

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State)

private theorem extract_odd_factor (a : Int) (nonzero : a ≠ 0) :
    ∃ k : Nat, ∃ m : Int, m % 2 = 1 ∧ a = (2 : Int)^k * m := by
  have split (size : Nat) : ∀ a : Int, a.natAbs ≤ size → a ≠ 0 →
      ∃ k : Nat, ∃ m : Int, m % 2 = 1 ∧ a = (2 : Int)^k * m := by
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro a sizeBound nonzero
      by_cases odd : a % 2 = 1
      · exact ⟨0,a,odd,by simp⟩
      · have double : a = 2 * (a / 2) := by omega
        have halfNonzero : a / 2 ≠ 0 := by omega
        have sizes := congrArg Int.natAbs double
        rw [Int.natAbs_mul] at sizes
        change a.natAbs = 2 * (a / 2).natAbs at sizes
        have positive := Int.natAbs_pos.mpr halfNonzero
        obtain ⟨k,m,parity,half⟩ :=
          ih (a / 2).natAbs (by omega) (a / 2) (Nat.le_refl _) halfNonzero
        refine ⟨k+1,m,parity,?_⟩
        calc
          a = 2 * (a / 2) := double
          _ = (2 : Int)^(k+1) * m := by
            rw [half,Int.pow_succ,← Int.mul_assoc,Int.mul_comm 2 ((2 : Int)^k)]
  exact split a.natAbs a (Nat.le_refl _) nonzero

private theorem boundsAbove_of_odd_and_pow_two {n : Nat} {word : BraidWord n}
    (cutoff : Int) {v : State word → Int} (m : Int) (odd : m % 2 = 1)
    (oddBound : IntegralBoundsAbove cutoff (fun t => m * v t))
    (k : Nat) (evenBound : IntegralBoundsAbove cutoff (fun t => (2 : Int)^k * v t)) :
    IntegralBoundsAbove cutoff v := by
  induction k with
  | zero => simpa only [Int.pow_zero,Int.one_mul] using evenBound
  | succ k ih =>
    apply ih
    have diff := (oddBound.mul ((2 : Int)^k)).sub (evenBound.mul (m / 2))
    have same : (fun t => (2 : Int)^k * (m * v t) - (m / 2) * ((2 : Int)^(k+1) * v t)) =
        fun t => (2 : Int)^k * v t := by
      funext t
      have right : (m / 2) * ((2 : Int)^(k+1) * v t) =
          ((2 : Int)^k * ((m / 2) * 2)) * v t := by
        rw [Int.pow_succ]
        ac_rfl
      rw [← Int.mul_assoc,right,← Int.sub_mul,← Int.mul_sub,
        show m - (m / 2) * 2 = 1 from by omega,Int.mul_one]
    exact same ▸ diff

private def PowerBound {n : Nat} {word : BraidWord n} (cutoff : Int) (k : Nat) (v : State word → Int) : Prop :=
  IntegralBoundsAbove cutoff (fun t => (2 : Int)^k * v t)

open Pivot (Above BoundsAbove supportedIn zero)
open BarNatanConjugation (monomialComplex)

/-- Binary acyclicity in a specified homological degree of the upper cut. -/
def BinaryUpperAcyclicInDegree (b : Braid) (cutoff degree : Int) : Prop :=
  ∀ v : State b.word → Bool, Above (fun t => t.bidegree.2) cutoff v →
    supportedIn (fun t => t.bidegree.1) degree v →
    (monomialComplex b.word).d v = zero →
    BoundsAbove (monomialComplex b.word) (fun t => t.bidegree.2) cutoff v

private theorem upper_cycle_is_twice_mod_boundary (b : Braid) (knot : IsKnot b)
    (cutoff degree : Int) (acyclic : BinaryUpperAcyclicInDegree b cutoff degree)
    {u : State b.word → Int} (cycle : IntegralUpperCycleInDegree cutoff degree u) :
    ∃ v : State b.word → Int, IntegralUpperCycleInDegree cutoff degree v ∧
      IntegralBoundsAbove cutoff (fun t => u t - 2 * v t) := by
  have twoZero : integralSpecialization u = fun t => 2 * (fun _ : State b.word => (0 : Int)) t := by
    simpa only [Int.mul_zero] using cycle.2.2
  obtain ⟨high,graded,closed⟩ :=
    modTwo_upper_cycle_of_double b cutoff degree cycle.1 cycle.2.1 twoZero
  obtain ⟨z,zHigh,w,wHigh,wEq⟩ :=
    (modTwo_bounds_above_iff_divisible_by_two b knot cutoff cycle.1).mp
      (acyclic (ReducedScalars.modTwo u) high graded closed)
  let v := projectHomological degree z
  let h := projectHomological (degree-1) w
  have eq : integralSpecialization h = fun t => u t - 2 * v t := by
    rw [show h = projectHomological (degree-1) w from rfl,integralSpecialization_projectHomological,
      show degree-1+1 = degree by omega,wEq]
    funext t
    by_cases same : t.bidegree.1 = degree
    · simp [projectHomological,v,same]
    · simp [projectHomological,v,same,cycle.2.1 t same]
  have vClosed : integralSpecialization v = fun _ => 0 := by
    have comp := integralSpecialization_square h
    rw [eq,integralSpecialization_difference,integralSpecialization_scale,cycle.2.2] at comp
    funext t
    have atT := congrFun comp t
    change 0 - 2 * integralSpecialization v t = 0 at atT
    omega
  refine ⟨v,⟨fun t ht => by simp [v,projectHomological,zHigh t ht],
      fun t ht => ite_eq_right ht,vClosed⟩,h,
    fun t ht => by simp [h,projectHomological,wHigh t ht],eq⟩

private theorem next_power_bounds_of_twice {n : Nat} {word : BraidWord n} {cutoff : Int}
    {u v : State word → Int} (j : Nat) (hu : PowerBound cutoff j u)
    (relation : IntegralBoundsAbove cutoff (fun t => u t - 2 * v t)) :
    PowerBound cutoff (j+1) v := by
  have diff := hu.sub (relation.mul ((2 : Int)^j))
  have eq : (fun t => (2 : Int)^j * u t - (2 : Int)^j * (u t - 2 * v t)) =
      fun t => (2 : Int)^(j+1) * v t := by
    funext t
    rw [Int.mul_sub,Int.pow_succ,Int.mul_assoc]
    omega
  change IntegralBoundsAbove cutoff (fun t => (2 : Int)^(j+1) * v t)
  exact eq ▸ diff

/-- A family with a common nonzero boundary multiplier and closed
under division by two modulo upper boundaries has a common odd
boundary multiplier. -/
theorem exists_odd_multiplier_of_upper_two_divisibility {n : Nat} {word : BraidWord n}
    (cutoff : Int) (C : (State word → Int) → Prop)
    (annihilator : ∃ a : Int, a ≠ 0 ∧ ∀ u, C u → IntegralBoundsAbove cutoff (fun t => a * u t))
    (divide : ∀ u, C u → ∃ v, C v ∧ IntegralBoundsAbove cutoff (fun t => u t - 2 * v t)) :
    ∃ m : Int, m % 2 = 1 ∧ ∀ u, C u → IntegralBoundsAbove cutoff (fun t => m * u t) := by
  let Kills (a : Int) := ∀ u, C u → IntegralBoundsAbove cutoff (fun t => a * u t)
  obtain ⟨a,nonzero,kill⟩ := annihilator
  change Kills a at kill
  obtain ⟨k,m,odd,factor⟩ := extract_odd_factor a nonzero
  have reduce (k : Nat) : Kills ((2 : Int)^k * m) → Kills m := by
    induction k with
    | zero =>
      intro killsZero
      simpa only [Int.pow_zero,Int.one_mul] using killsZero
    | succ k ih =>
      intro killsSucc
      apply ih
      intro x hx
      obtain ⟨y,hy,rel⟩ := divide x hx
      have yKilled := killsSucc y hy
      have sum := (rel.mul ((2 : Int)^k * m)).add yKilled
      have eq : (fun t => ((2 : Int)^k * m) * (x t - 2 * y t) + ((2 : Int)^(k+1) * m) * y t) =
          fun t => ((2 : Int)^k * m) * x t := by
        funext t
        have product : ((2 : Int)^(k+1) * m) * y t = ((2 : Int)^k * m) * (2 * y t) := by
          rw [Int.pow_succ]
          ac_rfl
        rw [Int.mul_sub,product,Int.sub_add_cancel]
      exact eq ▸ sum
  exact ⟨m,odd,reduce k (factor ▸ kill)⟩

/-- If the binary upper homology vanishes in a degree, the integral
upper cohomology in that degree has no nonzero two-primary class. -/
theorem integral_boundsAbove_of_power_of_binary_acyclic_degree (b : Braid) (knot : IsKnot b)
    (cutoff degree : Int) (acyclic : BinaryUpperAcyclicInDegree b cutoff degree)
    {u : State b.word → Int} (cycle : IntegralUpperCycleInDegree cutoff degree u)
    (j : Nat) (bound : IntegralBoundsAbove cutoff (fun t => (2 : Int)^j * u t)) :
    IntegralBoundsAbove cutoff u := by
  let C (v : State b.word → Int) := IntegralUpperCycleInDegree cutoff degree v ∧ ∃ i : Nat, PowerBound cutoff i v
  obtain ⟨a,nonzero,uniform⟩ := exists_integral_upper_torsion_annihilator b knot cutoff
  have kill : ∀ v, C v → IntegralBoundsAbove cutoff (fun t => a * v t) := by
    rintro v ⟨_,i,atI⟩
    exact uniform v ⟨(2 : Int)^i,Int.pow_ne_zero (by decide),atI⟩
  have divide (v) : C v → ∃ w, C w ∧ IntegralBoundsAbove cutoff (fun t => v t - 2 * w t) := by
    rintro ⟨vCycle,i,atI⟩
    obtain ⟨w,wCycle,rel⟩ := upper_cycle_is_twice_mod_boundary b knot cutoff degree acyclic vCycle
    exact ⟨w,⟨wCycle,i+1,next_power_bounds_of_twice i atI rel⟩,rel⟩
  obtain ⟨m,odd,oddKill⟩ := exists_odd_multiplier_of_upper_two_divisibility cutoff C ⟨a,nonzero,kill⟩ divide
  exact boundsAbove_of_odd_and_pow_two cutoff m odd (oddKill u ⟨cycle,j,bound⟩) j bound

private theorem exists_uniform_two_primary_exponent (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (acyclic : RationalFiltration.AcyclicAbove (fun t : State b.word => t.bidegree.2)
      (specializedDifferential b.word) cutoff) :
    ∃ k, ∀ v : State b.word → Int, integralSupportedAbove cutoff v →
      integralSpecialization v = (fun _ => 0) → (∃ j, PowerBound cutoff j v) → PowerBound cutoff k v := by
  obtain ⟨a,nonzero,annihilate⟩ := exists_integral_upper_annihilator b knot cutoff acyclic
  obtain ⟨k,m,odd,factor⟩ := extract_odd_factor a nonzero
  refine ⟨k,fun v high closed ⟨j,atJ⟩ => ?_⟩
  let scaled (t : State b.word) := (2 : Int)^k * v t
  have oddBound : IntegralBoundsAbove cutoff (fun t => m * scaled t) := by
    have kill := annihilate v high closed
    rw [factor] at kill
    simpa only [scaled,← Int.mul_assoc,Int.mul_comm m ((2 : Int)^k)] using kill
  have evenBound : IntegralBoundsAbove cutoff (fun t => (2 : Int)^j * scaled t) := by
    have multiplied := atJ.mul ((2 : Int)^k)
    simpa only [scaled,← Int.mul_assoc,Int.mul_comm ((2 : Int)^j) ((2 : Int)^k)] using multiplied
  exact boundsAbove_of_odd_and_pow_two cutoff m odd oddBound j evenBound

private theorem order_two_of_successive_powers (b : Braid) (cutoff p : Int) {v : State b.word → Int}
    (cycle : IntegralUpperCycleInDegree cutoff p v) {k : Nat}
    (upper : PowerBound cutoff (k+1) v) (lower : ¬ PowerBound cutoff k v) :
    IntegralUpperOrderTwoInDegree cutoff p (fun t => (2 : Int)^k * v t) := by
  have high := cycle.mul ((2 : Int)^k)
  refine ⟨high.1,high.2.1,high.2.2,?_,lower⟩
  simpa only [PowerBound,Int.pow_succ,← Int.mul_assoc,Int.mul_comm 2 ((2 : Int)^k)] using upper

private theorem scalar_bounds_iff_dvd {n : Nat} {word : BraidWord n} {cutoff : Int} {k : Nat}
    {g : State word → Int} (killed : PowerBound cutoff (k+1) g)
    (survives : ¬ PowerBound cutoff k g) (m : Int) :
    IntegralBoundsAbove cutoff (fun t => m * g t) ↔ (2 : Int)^(k+1) ∣ m := by
  constructor
  · intro hm
    by_cases zero : m = 0
    · exact ⟨0,by rw [zero,Int.mul_zero]⟩
    · obtain ⟨j,o,odd,split⟩ := extract_odd_factor m zero
      have enough : k + 1 ≤ j := by
        apply Nat.le_of_not_gt
        intro tooSmall
        let v (t : State word) := (2 : Int)^j * g t
        have oddBound : IntegralBoundsAbove cutoff (fun t => o * v t) := by
          rw [split] at hm
          simpa only [v,← Int.mul_assoc,Int.mul_comm o ((2 : Int)^j)] using hm
        have powBound : IntegralBoundsAbove cutoff (fun t => (2 : Int)^(k+1) * v t) := by
          simpa only [v,← Int.mul_assoc,Int.mul_comm ((2 : Int)^(k+1)) ((2 : Int)^j)] using
            killed.mul ((2 : Int)^j)
        have filled := boundsAbove_of_odd_and_pow_two cutoff o odd oddBound (k+1) powBound
        apply survives
        have scaled := filled.mul ((2 : Int)^(k-j))
        simpa only [PowerBound,v,← Int.mul_assoc,← Int.pow_add,show k-j+j = k from by omega] using scaled
      refine ⟨(2 : Int)^(j-(k+1)) * o,?_⟩
      rw [← Int.mul_assoc,← Int.pow_add,show k + 1 + (j - (k + 1)) = j from by omega]
      exact split
  · rintro ⟨a,rfl⟩
    simpa only [Int.mul_comm a ((2 : Int)^(k+1)),← Int.mul_assoc] using killed.mul a

/-- The nonzero two-primary cohomology in the exceptional upper
subcomplex is cyclic in degree one. The generator is killed by
(2^{k+1}) and survives after multiplication by (2^k). -/
theorem positive_upper_two_primary_cyclic (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (binary : ∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ 2)
    (rational : rationalCanonicalLevel b knot = 0) :
    ∃ (k : Nat) (g : State b.word → Int),
      IntegralUpperCycleInDegree 2 1 g ∧
      IntegralBoundsAbove 2 (fun t => (2 : Int)^(k+1) * g t) ∧
      (∀ m : Int, IntegralBoundsAbove 2 (fun t => m * g t) ↔ (2 : Int)^(k+1) ∣ m) ∧
      ∀ v : State b.word → Int, IntegralUpperCycleInDegree 2 1 v →
        (∃ j : Nat, IntegralBoundsAbove 2 (fun t => (2 : Int)^j * v t)) →
        ∃ a : Int, IntegralBoundsAbove 2 (fun t => v t - a * g t) := by
  have acyclic := (rank_five_positive_rational_upper_cut_acyclic_iff b knot unit table ten rational 2).mpr
    (.inr (.inl rfl))
  obtain ⟨basis⟩ := Reduction.positive_binary_upper_basis b knot table ten binary
  obtain ⟨u,uHigh,uDegree,uClosed,uTwice,uNonboundary⟩ :=
    Exists.imp (fun _ h => h.1) (positive_upper_order_two_unique b knot table ten binary rational)
  obtain ⟨bound,bounds⟩ := exists_uniform_two_primary_exponent b knot 2 acyclic
  let upper (k : Nat) := ∀ v : State b.word → Int, IntegralUpperCycleInDegree 2 1 v →
    (∃ j, PowerBound 2 j v) → PowerBound 2 k v
  have zeroFails : ¬ upper 0 := by
    intro kill
    have one : PowerBound 2 1 u := by simpa only [PowerBound,Int.pow_succ,Int.pow_zero,Int.one_mul] using uTwice
    have impossible := kill u ⟨uHigh,uDegree,uClosed⟩ ⟨1,one⟩
    exact uNonboundary (by simpa only [PowerBound,Int.pow_zero,Int.one_mul] using impossible)
  have chooseGenerator (n : Nat) (h : upper n) :
      ∃ (k : Nat) (g : State b.word → Int), upper (k+1) ∧ IntegralUpperCycleInDegree 2 1 g ∧
        PowerBound 2 (k+1) g ∧ ¬ PowerBound 2 k g := by
    induction n with
    | zero => exact (zeroFails h).elim
    | succ k ih =>
      by_cases below : upper k
      · exact ih below
      · have witness : ∃ g : State b.word → Int, IntegralUpperCycleInDegree 2 1 g ∧
            (∃ j, PowerBound 2 j g) ∧ ¬ PowerBound 2 k g := by
          apply Classical.byContradiction
          intro noWitness
          apply below
          intro g cycle kills
          exact Classical.byContradiction (fun notLower => noWitness ⟨g,cycle,kills,notLower⟩)
        obtain ⟨g,cycle,kills,survives⟩ := witness
        exact ⟨k,g,h,cycle,h g cycle kills,survives⟩
  obtain ⟨k,g,upperBound,gCycle,gBound,gSurvives⟩ :=
    chooseGenerator bound (fun v cycle => bounds v cycle.1 cycle.2.2)
  have gOrderTwo := order_two_of_successive_powers b 2 1 gCycle gBound gSurvives
  have spans (j : Nat) (within : j ≤ k+1) (v : State b.word → Int) (vCycle : IntegralUpperCycleInDegree 2 1 v)
      (vBound : PowerBound 2 j v) : ∃ a : Int, IntegralBoundsAbove 2 (fun t => v t - a * g t) := by
    induction j generalizing v with
    | zero =>
      exact ⟨0,by simpa only [PowerBound,Int.pow_zero,Int.one_mul,Int.zero_mul,Int.sub_zero] using vBound⟩
    | succ j ih =>
      by_cases early : PowerBound 2 j v
      · exact ih (by omega) v vCycle early
      · have vOrderTwo := order_two_of_successive_powers b 2 1 vCycle vBound early
        have rel := basis.integral_order_two_degree_one_unique knot vOrderTwo gOrderTwo
        let a := (2 : Int)^(k-j)
        let w (t : State b.word) := v t - a * g t
        have wCycle : IntegralUpperCycleInDegree 2 1 w := vCycle.sub (gCycle.mul a)
        have wBound : PowerBound 2 j w := by
          have same : (fun t => (2 : Int)^j * w t) =
              fun t => (2 : Int)^j * v t - (2 : Int)^k * g t := by
            funext t
            change (2 : Int)^j * (v t - (2 : Int)^(k-j) * g t) = _
            rw [Int.mul_sub,← Int.mul_assoc,← Int.pow_add,show j + (k-j) = k from by omega]
          change IntegralBoundsAbove 2 (fun t => (2 : Int)^j * w t)
          exact same.symm ▸ rel
        obtain ⟨d,hd⟩ := ih (by omega) w wCycle wBound
        refine ⟨a+d,?_⟩
        have same : (fun t => w t - d * g t) = fun t => v t - (a+d) * g t := by
          funext t
          change v t - a * g t - d * g t = v t - (a+d) * g t
          rw [Int.add_mul]
          omega
        exact same ▸ hd
  refine ⟨k,g,gCycle,gBound,scalar_bounds_iff_dvd gBound gSurvives,fun v cycle killed => ?_⟩
  exact spans (k+1) (Nat.le_refl _) v cycle (upperBound v cycle killed)

end Jones.Khovanov.RationalBarNatan
