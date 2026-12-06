import Proofs.KhovanovRationalAcyclicCut

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube
open IntegralIdempotents (canonicalVector canonicalVector_modTwo canonicalCoordinate canonicalCoordinate_modTwo)
open BarNatanConjugation (monomialComplex monomialClass monomialCoefficient)
open UnreducedCube (parity parity_add parity_mul eq_twice_of_parity_false)

variable {n : Nat} {word : BraidWord n}

def integralSupportedAbove (cutoff : Int) (z : State word → Int) : Prop :=
  ∀ t, t.bidegree.2 < cutoff → z t = 0

/-- The integral upper subcomplex contains a preimage of this vector. -/
def IntegralBoundsAbove (cutoff : Int) (z : State word → Int) : Prop :=
  ∃ w, integralSupportedAbove cutoff w ∧ integralSpecialization w = z

theorem integralSpecialization_difference (v w : State word → Int) :
    integralSpecialization (fun t => v t - w t) =
      fun t => integralSpecialization v t - integralSpecialization w t := by
  rw [show (fun t => v t - w t) = (fun t => v t + (-1) * w t) from funext (fun t => by omega),
    integralSpecialization_add,integralSpecialization_scale]
  funext t
  change integralSpecialization v t + (-1) * integralSpecialization w t =
    integralSpecialization v t - integralSpecialization w t
  omega

theorem IntegralBoundsAbove.mul {cutoff : Int} {z : State word → Int}
    (bounds : IntegralBoundsAbove cutoff z) (m : Int) :
    IntegralBoundsAbove cutoff (fun t => m * z t) := by
  obtain ⟨v,high,hv⟩ := bounds
  refine ⟨fun t => m * v t,?_,?_⟩
  · intro t ht
    change m * v t = 0
    rw [high t ht,Int.mul_zero]
  · rw [integralSpecialization_scale,hv]

theorem IntegralBoundsAbove.add {cutoff : Int} {u z : State word → Int}
    (first : IntegralBoundsAbove cutoff u) (second : IntegralBoundsAbove cutoff z) :
    IntegralBoundsAbove cutoff (fun t => u t + z t) := by
  obtain ⟨v,vHigh,hv⟩ := first
  obtain ⟨w,wHigh,hw⟩ := second
  refine ⟨fun t => v t + w t,?_,?_⟩
  · intro t ht
    change v t + w t = 0
    rw [vHigh t ht,wHigh t ht,Int.zero_add]
  · rw [integralSpecialization_add,hv,hw]

theorem IntegralBoundsAbove.sub {cutoff : Int} {u z : State word → Int}
    (first : IntegralBoundsAbove cutoff u) (second : IntegralBoundsAbove cutoff z) :
    IntegralBoundsAbove cutoff (fun t => u t - z t) := by
  obtain ⟨v,vHigh,hv⟩ := first
  obtain ⟨w,wHigh,hw⟩ := second
  refine ⟨fun t => v t - w t,?_,?_⟩
  · intro t ht
    change v t - w t = 0
    rw [vHigh t ht,wHigh t ht,Int.sub_self]
  · rw [integralSpecialization_difference,hv,hw]

/-- Saturation at two of the boundaries of the integral subcomplex
in quantum filtration at least `cutoff`. -/
def upperBoundariesSaturatedAtTwo (word : BraidWord n) (cutoff : Int) : Prop :=
  ∀ u v : State word → Int, integralSupportedAbove cutoff v →
    integralSpecialization v = (fun t => 2 * u t) →
    ∃ w, integralSupportedAbove cutoff w ∧ integralSpecialization w = u

/-- An integral cycle with nonzero canonical coordinate gives a rational
class in the same quantum filtration. -/
theorem rationalClassAbove_of_nonzero_integral_cycle (b : Braid) (cutoff : Int) (u : State b.word → Int)
    (closed : integralSpecialization u = fun _ => 0) (high : integralSupportedAbove cutoff u)
    (nonzero : canonicalCoordinate b.word u ≠ 0) : rationalCanonicalClassAbove b cutoff := by
  let z : (specializedComplex b.word).Cycle := ⟨rationalize u, by
    change specializedDifferential b.word (rationalize u) = fun _ => 0
    rw [← rationalize_integralSpecialization, closed]
    funext t
    exact Rat.intCast_zero⟩
  refine ⟨z, ?_, ?_⟩
  · intro t ht
    change (u t : Rat) = 0
    rw [high t ht, Rat.intCast_zero]
  · intro zero
    obtain ⟨v,hv⟩ := ((specializedComplex b.word).classOf_eq_zero_iff z).mp zero
    change specializedDifferential b.word v = rationalize u at hv
    have eval := canonicalCoordinateRat_boundary v
    rw [hv, canonicalCoordinateRat_rationalize] at eval
    exact nonzero (Rat.intCast_inj.mp eval)

/-- An integral cycle of odd canonical coordinate gives a rational
class in the same quantum filtration. -/
theorem rationalClassAbove_of_odd_integral_cycle (b : Braid) (cutoff : Int) (u : State b.word → Int)
    (closed : integralSpecialization u = fun _ => 0) (high : integralSupportedAbove cutoff u)
    (odd : parity (canonicalCoordinate b.word u) = true) : rationalCanonicalClassAbove b cutoff :=
  rationalClassAbove_of_nonzero_integral_cycle b cutoff u closed high (fun vanishes => by
    rw [vanishes] at odd
    contradiction)

/-- Retain the component in the specified homological degree. -/
def projectHomological (i : Int) (v : State word → Int) (t : State word) : Int :=
  if t.bidegree.1 = i then v t else 0

theorem integralSpecialization_projectHomological (i : Int) (v : State word → Int) :
    integralSpecialization (projectHomological i v) = projectHomological (i + 1) (integralSpecialization v) := by
  have cast (j : Int) (w : State word → Int) :
      rationalize (projectHomological j w) =
        RationalFiltration.weightProjection (fun t => t.bidegree.1) j (rationalize w) := by
    funext t
    by_cases h : t.bidegree.1 = j <;> simp [rationalize, projectHomological, RationalFiltration.weightProjection, h]
  have projected : rationalize (integralSpecialization (projectHomological i v)) =
      rationalize (projectHomological (i + 1) (integralSpecialization v)) := by
    rw [rationalize_integralSpecialization, cast, cast,
      RationalFiltration.Linear.map_weightProjection specializedDifferential_graded, rationalize_integralSpecialization]
  exact funext fun t => Rat.intCast_inj.mp (congrFun projected t)

/-- A doubled boundary in one homological degree can be lifted
one degree lower while keeping the same filtration bound. -/
theorem exists_homogeneous_upper_double_preimage {cutoff p : Int} {u v : State word → Int}
    (high : integralSupportedAbove cutoff v)
    (degree : ∀ t, t.bidegree.1 ≠ p + 1 → u t = 0)
    (twice : integralSpecialization v = fun t => 2 * u t) :
    ∃ z, integralSupportedAbove cutoff z ∧ (∀ t, t.bidegree.1 ≠ p → z t = 0) ∧
      integralSpecialization z = fun t => 2 * u t := by
  refine ⟨projectHomological p v, fun t below => by simp [projectHomological,high t below],
    fun t off => ite_eq_right off,?_⟩
  rw [integralSpecialization_projectHomological,twice]
  funext t
  by_cases same : t.bidegree.1 = p + 1
  · simp [projectHomological,same]
  · simp [projectHomological,same,degree t same]

private theorem canonical_homological_zero {t : State word}
    (canonical : t.bits = (BarNatanColoring.canonical word).bits) : t.bidegree.1 = 0 := by
  change homologicalDegree word (codeHeight t.bits) = 0
  rw [canonical]
  exact BarNatanColoring.canonical_homological_degree word

theorem canonicalVector_eq_zero_off_degree_zero {t : State word} (off : t.bidegree.1 ≠ 0) :
    canonicalVector word t = 0 :=
  IntegralIdempotents.canonicalVector_off (fun same => off (canonical_homological_zero same))

theorem canonicalCoordinate_projectHomological (v : State word → Int) :
    canonicalCoordinate word (projectHomological 0 v) = canonicalCoordinate word v := by
  unfold canonicalCoordinate
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases same : t.bidegree.1 = 0
  · rw [projectHomological, ite_eq_left same]
  · have off := IntegralIdempotents.canonicalWeight_off (word := word) (t := t)
      (fun h => same (canonical_homological_zero h))
    rw [off, Int.mul_zero, Int.mul_zero]

private theorem rationalClassAbove_of_corrected_lift (b : Braid) (cutoff : Int)
    (u v w : State b.word → Int) (vHigh : integralSupportedAbove cutoff v)
    (wHigh : integralSupportedAbove cutoff w) (twice : integralSpecialization v = fun t => 2 * u t)
    (preimage : integralSpecialization w = u)
    (odd : parity (canonicalCoordinate b.word v) = true) : rationalCanonicalClassAbove b cutoff := by
  let lifted (t : State b.word) := v t + (-2 : Int) * w t
  have high : integralSupportedAbove cutoff lifted := by
    intro t ht
    simp [lifted, vHigh t ht, wHigh t ht]
  have closed : integralSpecialization lifted = fun _ => 0 := by
    rw [show lifted = (fun t => v t + (-2 : Int) * w t) from rfl,
      integralSpecialization_add, integralSpecialization_scale, twice, preimage]
    funext t
    change 2 * u t + (-2 : Int) * u t = 0
    omega
  have parityEq : ReducedScalars.modTwo lifted = ReducedScalars.modTwo v := by
    funext t
    change parity (v t + (-2 : Int) * w t) = parity (v t)
    rw [parity_add, parity_mul, show parity (-2) = false by decide, Bool.false_and, Bool.xor_false]
  apply rationalClassAbove_of_odd_integral_cycle b cutoff lifted closed high
  rwa [canonicalCoordinate_modTwo, parityEq, ← canonicalCoordinate_modTwo]

private theorem canonicalLift_odd (b : Braid) (z : (monomialComplex b.word).Cycle)
    (rep : (Quotient.mk _ z : (monomialComplex b.word).Homology) = monomialClass b true) :
    parity (canonicalCoordinate b.word (ReducedScalars.binaryLift z.val)) = true := by
  rw [canonicalCoordinate_modTwo, ReducedScalars.modTwo_binaryLift]
  change monomialCoefficient b (Quotient.mk _ z) = true
  rw [rep, BarNatanConjugation.monomialCoefficient_class]

/-- A nonzero class of order two in homological degree one of the
upper subcomplex, with its degree-zero preimage after doubling. The
class becomes a boundary in the full complex. -/
def UpperCutOrderTwo (b : Braid) (cutoff : Int) : Prop :=
  ∃ u v : State b.word → Int, integralSupportedAbove cutoff u ∧ integralSupportedAbove cutoff v ∧
    (∀ t, t.bidegree.1 ≠ 1 → u t = 0) ∧ (∀ t, t.bidegree.1 ≠ 0 → v t = 0) ∧
    parity (canonicalCoordinate b.word v) = true ∧
    integralSpecialization u = (fun _ => 0) ∧ integralSpecialization v = (fun t => 2 * u t) ∧
    (∀ w, integralSupportedAbove cutoff w → integralSpecialization w ≠ u) ∧
    ∃ w, integralSpecialization w = u

/-- If the binary class lies higher in the filtration, the connecting
map from the binary class yields an order-two class in the upper subcomplex. -/
theorem upper_order_two_of_modTwo_above_rational (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (binary : Reduction.canonicalClassAbove b cutoff) (rational : ¬ rationalCanonicalClassAbove b cutoff) :
    UpperCutOrderTwo b cutoff := by
  obtain ⟨z,high,rep⟩ := binary
  let v := projectHomological 0 (ReducedScalars.binaryLift z.val)
  have vHigh : integralSupportedAbove cutoff v := by
    intro t ht
    simp [v, projectHomological, ReducedScalars.binaryLift, high t ht]
  have even : ReducedScalars.modTwo (integralSpecialization v) = Pivot.zero := by
    rw [show v = projectHomological 0 (ReducedScalars.binaryLift z.val) from rfl,
      integralSpecialization_projectHomological]
    have eq : ReducedScalars.modTwo (integralSpecialization (ReducedScalars.binaryLift z.val)) = Pivot.zero := by
      rw [modTwo_integralSpecialization, ReducedScalars.modTwo_binaryLift, z.property]
    funext t
    change parity (projectHomological 1 (integralSpecialization (ReducedScalars.binaryLift z.val)) t) = false
    unfold projectHomological
    split
    · exact congrFun eq t
    · rfl
  let u (t : State b.word) := integralSpecialization v t / 2
  have twice : integralSpecialization v = fun t => 2 * u t :=
    funext fun t => eq_twice_of_parity_false (congrFun even t)
  have uHigh : integralSupportedAbove cutoff u := by
    intro t ht
    change integralSpecialization v t / 2 = 0
    rw [integral_preserves_quantum b knot cutoff v vHigh t ht]
    rfl
  have uDegree (t : State b.word) (off : t.bidegree.1 ≠ 1) : u t = 0 := by
    change integralSpecialization (projectHomological 0 _) t / 2 = 0
    rw [integralSpecialization_projectHomological]
    exact congrArg (· / 2) (ite_eq_right off)
  have closed : integralSpecialization u = fun _ => 0 := by
    have eq := integralSpecialization_square v
    rw [twice, integralSpecialization_scale] at eq
    funext t
    have atT := congrFun eq t
    change 2 * integralSpecialization u t = 0 at atT
    omega
  have odd : parity (canonicalCoordinate b.word v) = true := by
    rw [show v = projectHomological 0 (ReducedScalars.binaryLift z.val) from rfl,
      canonicalCoordinate_projectHomological]
    exact canonicalLift_odd b z rep
  refine ⟨u,v,uHigh,vHigh,uDegree,fun t off => ite_eq_right off,odd,closed,twice,?_,
    integralSpecialization_saturatedAtTwo b knot u v twice⟩
  intro w wHigh hw
  exact rational (rationalClassAbove_of_corrected_lift b cutoff u v w vHigh wHigh twice hw odd)

/-- Saturation in the upper subcomplex lifts the filtration test
from the binary canonical class to the rational one. -/
theorem rationalClassAbove_of_modTwo_of_upper_saturated (b : Braid) (cutoff : Int)
    (sat : upperBoundariesSaturatedAtTwo b.word cutoff) (high : Reduction.canonicalClassAbove b cutoff) :
    rationalCanonicalClassAbove b cutoff := by
  obtain ⟨z,zHigh,rep⟩ := high
  let w := ReducedScalars.binaryLift z.val
  have reduction : ReducedScalars.modTwo w = z.val := ReducedScalars.modTwo_binaryLift _
  have wHigh : integralSupportedAbove cutoff w := by
    intro t ht
    simp [w, ReducedScalars.binaryLift, zHigh t ht]
  have even : ReducedScalars.modTwo (integralSpecialization w) = Pivot.zero := by
    rw [modTwo_integralSpecialization, reduction, z.property]
  let half (t : State b.word) := integralSpecialization w t / 2
  have twice : integralSpecialization w = fun t => 2 * half t :=
    funext fun t => eq_twice_of_parity_false (congrFun even t)
  obtain ⟨v,vHigh,preimage⟩ := sat half w wHigh twice
  exact rationalClassAbove_of_corrected_lift b cutoff half w v wHigh vHigh twice preimage (canonicalLift_odd b z rep)

/-- Keep coordinates strictly below the cutoff, as representatives
of the quotient by the upper quantum subcomplex. -/
def projectBelow (cutoff : Int) (v : State word → Int) (t : State word) : Int :=
  if t.bidegree.2 < cutoff then v t else 0

/-- The lower quotient differential depends only on input coordinates
strictly below the cutoff. -/
theorem integralSpecialization_agrees_below (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (u v : State b.word → Int) (agree : ∀ t, t.bidegree.2 < cutoff → u t = v t) :
    ∀ t, t.bidegree.2 < cutoff → integralSpecialization u t = integralSpecialization v t := by
  intro t below
  have high : integralSupportedAbove cutoff (fun s => u s - v s) := by
    intro s off
    change u s - v s = 0
    rw [agree s off,Int.sub_self]
  have same := integral_preserves_quantum b knot cutoff _ high t below
  rw [integralSpecialization_difference] at same
  change integralSpecialization u t - integralSpecialization v t = 0 at same
  omega

/-- Saturation at two of boundaries after projection below the cutoff. -/
def lowerBoundariesSaturatedAtTwo (word : BraidWord n) (cutoff : Int) : Prop :=
  IntegralRank.SaturatedAtTwo (fun v => projectBelow cutoff (integralSpecialization (word := word) v))

private theorem integral_multiple {α : Type} [DecidableEq α] (ls : List α) (complete : ∀ t, t ∈ ls)
    (v : α → Rat) : ∃ a : Int, a ≠ 0 ∧ ∃ w : α → Int, (fun t => (w t : Rat)) = fun t => (a : Rat) * v t := by
  let extend : Option α → Rat := fun t => match t with | none => 1 | some x => v x
  have full (t : Option α) : t ∈ none :: ls.map some := by
    cases t with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (complete x))
  obtain ⟨a,nonzero,w,lift⟩ := IntegralRank.clear_denominators (none :: ls.map some) full extend
  have multiplier : (w none : Rat) = a := by simpa only [extend, Rat.mul_one] using congrFun lift none
  refine ⟨w none, ?_, fun t => w (some t), ?_⟩
  · intro zero
    rw [zero, Rat.intCast_zero] at multiplier
    exact nonzero multiplier.symm
  · funext t
    rw [multiplier]
    exact congrFun lift (some t)

/-- If the rational upper subcomplex is acyclic, every integral
cycle in the cut has a nonzero boundary multiple within the cut. -/
theorem integral_upper_cycle_boundary_multiple (b : Braid) (cutoff : Int)
    (acyclic : RationalFiltration.AcyclicAbove (fun s : State b.word => s.bidegree.2)
      (specializedDifferential b.word) cutoff)
    (z : State b.word → Int) (high : integralSupportedAbove cutoff z)
    (closed : integralSpecialization z = fun _ => 0) :
    ∃ a : Int, a ≠ 0 ∧ ∃ w, integralSupportedAbove cutoff w ∧
      integralSpecialization w = fun t => a * z t := by
  have highRat : RationalFiltration.Filtered (fun s : State b.word => s.bidegree.2) cutoff (rationalize z) := by
    intro t ht
    change (z t : Rat) = 0
    rw [high t ht, Rat.intCast_zero]
  have closedRat : specializedDifferential b.word (rationalize z) = RationalFiltration.zero := by
    rw [← rationalize_integralSpecialization, closed]
    rfl
  obtain ⟨v,vHigh,boundary⟩ := acyclic (rationalize z) highRat closedRat
  obtain ⟨a,nonzero,w,lift⟩ := integral_multiple (states b.word) mem_states v
  refine ⟨a,nonzero,w,?_,?_⟩
  · intro t ht
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_zero, congrFun lift t, vHigh t ht, Rat.mul_zero]
  · have eq : rationalize (integralSpecialization w) =
        RationalFiltration.scale (a : Rat) (rationalize z) := by
      rw [rationalize_integralSpecialization, show rationalize w = RationalFiltration.scale (a : Rat) v from lift,
        (specializedDifferential b.word).map_scale, boundary]
    funext t
    apply Rat.intCast_inj.mp
    simpa only [Rat.intCast_mul,rationalize,RationalFiltration.scale] using congrFun eq t

/-- Clearing a single rational preimage map bounds the denominators
needed for every integral vector that is a rational upper boundary. -/
theorem exists_integral_upper_boundary_denominator (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    ∃ a : Int, a ≠ 0 ∧ ∀ z : State b.word → Int,
      (∃ w : State b.word → Rat, RationalFiltration.Filtered (fun s => s.bidegree.2) cutoff w ∧
        specializedDifferential b.word w = rationalize z) →
      IntegralBoundsAbove cutoff (fun t => a * z t) := by
  obtain ⟨H,stays,preimage⟩ := exists_linear_upper_boundary_preimages b knot cutoff
  let entries := (states b.word).flatMap (fun s => (states b.word).map (fun t => (s,t)))
  have complete (p : State b.word × State b.word) : p ∈ entries :=
    List.mem_flatMap.mpr ⟨p.1,mem_states _,List.mem_map.mpr ⟨p.2,mem_states _,rfl⟩⟩
  obtain ⟨a,nonzero,M,entry⟩ := integral_multiple entries complete
    (fun p => H (RationalFiltration.basisVector p.1) p.2)
  refine ⟨a,nonzero,fun z ⟨p,pHigh,boundary⟩ => ?_⟩
  let w (t : State b.word) : Int := ((states b.word).map (fun s => z s * M (s,t))).sum
  have lift : rationalize w = RationalFiltration.scale (a : Rat) (H (rationalize z)) := by
    rw [← H.map_scale,H.by_columns (states b.word) mem_states (states_nodup _)]
    funext t
    change (((states b.word).map (fun s => z s * M (s,t))).sum : Rat) =
      ((states b.word).map (fun s => ((a : Rat) * (z s : Rat)) * H (RationalFiltration.basisVector s) t)).sum
    rw [IntegralRank.sum_intCast]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    have value : (M (s,t) : Rat) = (a : Rat) * H (RationalFiltration.basisVector s) t :=
      congrFun entry (s,t)
    rw [Rat.intCast_mul,value,← Rat.mul_assoc,Rat.mul_comm (z s : Rat) (a : Rat)]
  have preimageZ : specializedDifferential b.word (H (rationalize z)) = rationalize z := by
    rw [← boundary]
    exact preimage p pHigh
  refine ⟨w,?_,?_⟩
  · intro t ht
    apply Rat.intCast_inj.mp
    have read := congrFun lift t
    change (w t : Rat) = (a : Rat) * H (rationalize z) t at read
    rw [stays (rationalize z) t ht,Rat.mul_zero] at read
    exact read
  · have eq : rationalize (integralSpecialization w) =
        RationalFiltration.scale (a : Rat) (rationalize z) := by
      rw [rationalize_integralSpecialization,lift,(specializedDifferential b.word).map_scale,
        preimageZ]
    funext t
    apply Rat.intCast_inj.mp
    simpa only [Rat.intCast_mul,rationalize,RationalFiltration.scale] using congrFun eq t

/-- A single nonzero integer annihilates the torsion in the integral
cohomology of any upper cut. -/
theorem exists_integral_upper_torsion_annihilator (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    ∃ a : Int, a ≠ 0 ∧ ∀ z : State b.word → Int,
      (∃ m : Int, m ≠ 0 ∧ IntegralBoundsAbove cutoff (fun t => m * z t)) →
      IntegralBoundsAbove cutoff (fun t => a * z t) := by
  obtain ⟨a,nonzero,clear⟩ := exists_integral_upper_boundary_denominator b knot cutoff
  refine ⟨a,nonzero,fun z ⟨m,nonzeroM,v,high,boundary⟩ => clear z ?_⟩
  let scale := (1 : Rat) / (m : Rat)
  have nonzeroRat : (m : Rat) ≠ 0 := fun h => nonzeroM (Rat.intCast_inj.mp h)
  refine ⟨RationalFiltration.scale scale (rationalize v),fun t ht => ?_,?_⟩
  · change scale * (v t : Rat) = 0
    rw [high t ht,Rat.intCast_zero,Rat.mul_zero]
  · have eq : specializedDifferential b.word (rationalize v) =
        RationalFiltration.scale (m : Rat) (rationalize z) := by
      rw [← rationalize_integralSpecialization,boundary]
      funext t
      exact Rat.intCast_mul m (z t)
    rw [(specializedDifferential b.word).map_scale,eq]
    funext t
    change scale * ((m : Rat) * (z t : Rat)) = (z t : Rat)
    rw [← Rat.mul_assoc,show scale * (m : Rat) = 1 from Rat.div_mul_cancel nonzeroRat,Rat.one_mul]

/-- On an acyclic rational upper cut, the common denominator
annihilates every integral cohomology class. -/
theorem exists_integral_upper_annihilator (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (acyclic : RationalFiltration.AcyclicAbove (fun s : State b.word => s.bidegree.2)
      (specializedDifferential b.word) cutoff) :
    ∃ a : Int, a ≠ 0 ∧ ∀ z : State b.word → Int, integralSupportedAbove cutoff z →
      integralSpecialization z = (fun _ => 0) → IntegralBoundsAbove cutoff (fun t => a * z t) := by
  obtain ⟨a,nonzero,kill⟩ := exists_integral_upper_torsion_annihilator b knot cutoff
  refine ⟨a,nonzero,fun z high closed => kill z ?_⟩
  obtain ⟨m,mNonzero,w,wHigh,bounds⟩ := integral_upper_cycle_boundary_multiple b cutoff acyclic z high closed
  exact ⟨m,mNonzero,w,wHigh,bounds⟩

private theorem modTwoClassAbove_of_low_boundary (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (v : Pivot.Vector (State b.word))
    (onLow : ∀ t, t.bidegree.2 < cutoff → (monomialComplex b.word).d v t =
      ReducedScalars.modTwo (canonicalVector b.word) t) : Reduction.canonicalClassAbove b cutoff := by
  let C := monomialComplex b.word
  let w := BarNatanConjugation.monomialRepresentative b true
  have same : w.val = ReducedScalars.modTwo (canonicalVector b.word) := by
    rw [canonicalVector_modTwo, ← BarNatanConjugation.project_canonical_basis b knot,
      ← BarNatanConjugation.monomialRepresentative_changeCube b true,
      BarNatanBasisChange.changeCube_involutive]
  let z : C.Cycle := ⟨Pivot.add w.val (C.d v), by rw [C.map_add, w.property, C.square_zero, Pivot.add_zero]⟩
  refine ⟨z, ?_, ?_⟩
  · intro t ht
    change (w.val t ^^ C.d v t) = false
    rw [onLow t ht, ← same, Bool.xor_self]
  · rw [← BarNatanConjugation.monomialRepresentative_class b true]
    apply Quotient.sound
    exact ⟨v, by change C.d v = Pivot.add (Pivot.add w.val (C.d v)) w.val
                 rw [Pivot.add_comm w.val (C.d v), Pivot.add_assoc, Pivot.add_self, Pivot.add_zero]⟩

/-- A rational canonical lift gives a common integral denominator for the
boundary equations below the cutoff. -/
theorem projectedCanonical_boundary_multiple (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (high : rationalCanonicalClassAbove b cutoff) :
    ∃ m : Int, m ≠ 0 ∧ ∃ w : State b.word → Int,
      projectBelow cutoff (integralSpecialization w) = fun t => m * projectBelow cutoff (canonicalVector b.word) t := by
  obtain ⟨z,zHigh,nonzero⟩ := high
  obtain ⟨v,difference⟩ := canonicalCycle_boundary_difference b knot z
  let a := canonicalCoordinateRat b.word z.val
  have aNonzero : a ≠ 0 := canonicalCoordinateRat_nonzero b knot z nonzero
  let preimage := RationalFiltration.scale (-(1 / a)) v
  have low (t : State b.word) (ht : t.bidegree.2 < cutoff) :
      specializedDifferential b.word preimage t = (canonicalVector b.word t : Rat) := by
    have zZero : z.val t = 0 := zHigh t ht
    rw [show preimage = RationalFiltration.scale (-(1 / a)) v from rfl, (specializedDifferential b.word).map_scale]
    change -(1 / a) * specializedDifferential b.word v t = (canonicalVector b.word t : Rat)
    have eq := congrFun difference t
    change specializedDifferential b.word v t = z.val t - a * (canonicalVector b.word t : Rat) at eq
    rw [eq, zZero, Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg,
      ← Rat.mul_assoc, Rat.div_mul_cancel aNonzero, Rat.one_mul]
  obtain ⟨m,mNonzero,w,lift⟩ := integral_multiple (states b.word) mem_states preimage
  have scaled : rationalize (integralSpecialization w) =
      RationalFiltration.scale (m : Rat) (specializedDifferential b.word preimage) := by
    rw [rationalize_integralSpecialization, show rationalize w = RationalFiltration.scale (m : Rat) preimage from lift,
      (specializedDifferential b.word).map_scale]
  refine ⟨m,mNonzero,w,?_⟩
  funext t
  by_cases ht : t.bidegree.2 < cutoff
  · simp only [projectBelow, ht, ite_true]
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, ← low t ht]
    exact congrFun scaled t
  · simp [projectBelow, ht]

private theorem projectedCanonical_odd_boundary (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (m : Int) (odd : parity m = true) (u : State b.word → Int)
    (hu : projectBelow cutoff (integralSpecialization u) =
      fun t => m * projectBelow cutoff (canonicalVector b.word) t) :
    Reduction.canonicalClassAbove b cutoff := by
  apply modTwoClassAbove_of_low_boundary b knot cutoff (ReducedScalars.modTwo u)
  intro t ht
  have atT := congrFun hu t
  simp only [projectBelow, ht, ite_true] at atT
  have reduced := congrArg parity atT
  rw [parity_mul, odd, Bool.true_and] at reduced
  exact (congrFun (modTwo_integralSpecialization u) t).symm.trans reduced

private theorem odd_boundary_or_order_two_multiple {α : Type} {d : (α → Int) → α → Int}
    (target : α → Int) (a : Int) (ne : a ≠ 0) (v : α → Int) (boundary : d v = fun t => a * target t) :
    (∃ m : Int, parity m = true ∧ ∃ w, d w = fun t => m * target t) ∨
    (∃ m : Int, (∃ w, d w = fun t => 2 * (m * target t)) ∧ ∀ w, d w ≠ (fun t => m * target t)) := by
  suffices ∀ k (m : Int), m.natAbs = k → m ≠ 0 → ∀ u : α → Int, d u = (fun t => m * target t) →
      (∃ odd : Int, parity odd = true ∧ ∃ w, d w = fun t => odd * target t) ∨
      (∃ half : Int, (∃ w, d w = fun t => 2 * (half * target t)) ∧
        ∀ w, d w ≠ (fun t => half * target t)) from this _ a rfl ne v boundary
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro m size nonzero u eq
    by_cases odd : parity m = true
    · exact .inl ⟨m,odd,u,eq⟩
    · have factor : m = 2 * (m / 2) := eq_twice_of_parity_false (Bool.eq_false_iff.mpr odd)
      have halfNonzero : m / 2 ≠ 0 := fun h => nonzero (by simpa only [h, Int.mul_zero] using factor)
      have shrink : (m / 2).natAbs < k := by
        have abs := congrArg Int.natAbs factor
        rw [size, Int.natAbs_mul] at abs
        change k = 2 * (m / 2).natAbs at abs
        have positive := Int.natAbs_pos.mpr halfNonzero
        omega
      have even : d u = fun t => 2 * (m / 2 * target t) := by
        rw [eq]
        funext t
        rw [← Int.mul_assoc, ← factor]
      by_cases existsHalf : ∃ w, d w = fun t => m / 2 * target t
      · obtain ⟨w, hw⟩ := existsHalf
        exact ih _ shrink _ rfl halfNonzero w hw
      · exact .inr ⟨m / 2, ⟨u,even⟩, fun w hw => existsHalf ⟨w,hw⟩⟩

/-- The difference between an integral cycle and its canonical
multiple is killed in full homology by an odd integer. -/
theorem integral_canonical_difference_odd_boundary (b : Braid) (knot : IsKnot b)
    (z : State b.word → Int) (closed : integralSpecialization z = fun _ => 0) :
    ∃ a : Int, parity a = true ∧ ∃ w,
      integralSpecialization w = fun t => a * (z t - canonicalCoordinate b.word z * canonicalVector b.word t) := by
  let c : (specializedComplex b.word).Cycle := ⟨rationalize z,by
    change specializedDifferential b.word (rationalize z) = RationalFiltration.zero
    rw [← rationalize_integralSpecialization,closed]
    rfl⟩
  obtain ⟨w,hw⟩ := canonicalCycle_boundary_difference b knot c
  obtain ⟨m,nonzero,v,lift⟩ := integral_multiple (states b.word) mem_states w
  have scaled : rationalize (integralSpecialization v) =
      RationalFiltration.scale (m : Rat) (specializedDifferential b.word w) := by
    rw [rationalize_integralSpecialization,
      show rationalize v = RationalFiltration.scale (m : Rat) w from lift,
      (specializedDifferential b.word).map_scale]
  let diff (t : State b.word) := z t - canonicalCoordinate b.word z * canonicalVector b.word t
  have direct : integralSpecialization v = fun t => m * diff t := by
    funext t
    apply Rat.intCast_inj.mp
    have equality := congrFun scaled t
    change (integralSpecialization v t : Rat) =
      (m : Rat) * specializedDifferential b.word w t at equality
    have value := congrFun hw t
    change specializedDifferential b.word w t =
      (z t : Rat) - canonicalCoordinateRat b.word (rationalize z) * (canonicalVector b.word t : Rat) at value
    rw [canonicalCoordinateRat_rationalize] at value
    rw [value] at equality
    simpa only [diff,Rat.intCast_mul,Rat.intCast_sub] using equality
  rcases odd_boundary_or_order_two_multiple diff m nonzero v direct with
    odd | ⟨a,⟨w',hw'⟩,no⟩
  · exact odd
  · obtain ⟨z',hz'⟩ := integralSpecialization_saturatedAtTwo b knot (fun t => a * diff t) w' hw'
    exact (no z' hz').elim

/-- Saturation at two in the quotient by the upper subcomplex lets
a rational canonical representative give a binary one at the same cutoff. -/
theorem modTwoClassAbove_of_rational_of_lower_saturated (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (sat : lowerBoundariesSaturatedAtTwo b.word cutoff)
    (high : rationalCanonicalClassAbove b cutoff) : Reduction.canonicalClassAbove b cutoff := by
  obtain ⟨m,nonzero,u,hu⟩ := projectedCanonical_boundary_multiple b knot cutoff high
  rcases odd_boundary_or_order_two_multiple
    (d := fun w => projectBelow cutoff (integralSpecialization (word := b.word) w)) _ m nonzero u hu with
    ⟨a,odd,w,hw⟩ | ⟨a,⟨w,hw⟩,nonboundary⟩
  · exact projectedCanonical_odd_boundary b knot cutoff a odd w hw
  · obtain ⟨v,hv⟩ := sat (fun t => a * projectBelow cutoff (canonicalVector b.word) t) w hw
    exact (nonboundary v hv).elim

/-- A nonzero order-two multiple of the projected integral canonical class
in the lower quotient, with a preimage in homological degree minus one
after doubling. -/
def LowerCanonicalCutOrderTwo (b : Braid) (cutoff : Int) : Prop :=
  ∃ (m : Int) (u v : State b.word → Int),
    u = (fun t => m * projectBelow cutoff (canonicalVector b.word) t) ∧
    (∀ t, t.bidegree.1 ≠ 0 → u t = 0) ∧ (∀ t, t.bidegree.1 ≠ -1 → v t = 0) ∧
    projectBelow cutoff (integralSpecialization u) = (fun _ => 0) ∧
    projectBelow cutoff (integralSpecialization v) = (fun t => 2 * u t) ∧
    (∀ w, projectBelow cutoff (integralSpecialization w) ≠ u)

/-- If the rational class lies higher in the filtration, the integral
canonical class generates order-two torsion in the lower quotient. -/
theorem lower_order_two_of_rational_above_modTwo (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (rational : rationalCanonicalClassAbove b cutoff) (binary : ¬ Reduction.canonicalClassAbove b cutoff) :
    LowerCanonicalCutOrderTwo b cutoff := by
  obtain ⟨a,nonzero,w,hw⟩ := projectedCanonical_boundary_multiple b knot cutoff rational
  rcases odd_boundary_or_order_two_multiple
    (d := fun w => projectBelow cutoff (integralSpecialization (word := b.word) w)) _ a nonzero w hw with
    ⟨m,odd,v,hv⟩ | ⟨m,⟨v,hv⟩,nonboundary⟩
  · exact (binary (projectedCanonical_odd_boundary b knot cutoff m odd v hv)).elim
  · let u (t : State b.word) := m * projectBelow cutoff (canonicalVector b.word) t
    have uDegree (t : State b.word) (off : t.bidegree.1 ≠ 0) : u t = 0 := by
      have zero := IntegralIdempotents.canonicalVector_off (word := b.word) (t := t)
        (fun h => off (canonical_homological_zero h))
      simp [u, projectBelow, zero]
    let preimage := projectHomological (-1) v
    have twice : projectBelow cutoff (integralSpecialization preimage) = fun t => 2 * u t := by
      rw [show preimage = projectHomological (-1) v from rfl, integralSpecialization_projectHomological]
      funext t
      by_cases same : t.bidegree.1 = 0
      · unfold projectBelow projectHomological
        rw [show (-1 : Int) + 1 = 0 from rfl, ite_eq_left same]
        exact congrFun hv t
      · unfold projectBelow projectHomological
        rw [show (-1 : Int) + 1 = 0 from rfl, ite_eq_right same, uDegree t same, Int.mul_zero]
        split <;> rfl
    refine ⟨m,u,preimage,rfl,uDegree,fun t off => ite_eq_right off,?_,twice,nonboundary⟩
    · have eq := integralSpecialization_square v
      let defect (t : State b.word) := integralSpecialization v t + (-2 : Int) * u t
      have high : integralSupportedAbove cutoff defect := by
        intro t ht
        have atT := congrFun hv t
        change projectBelow cutoff (integralSpecialization v) t = 2 * u t at atT
        rw [projectBelow, ite_eq_left ht] at atT
        change integralSpecialization v t + (-2 : Int) * u t = 0
        rw [atT]
        omega
      funext t
      by_cases ht : t.bidegree.2 < cutoff
      · rw [projectBelow, ite_eq_left ht]
        have atT := integral_preserves_quantum b knot cutoff defect high t ht
        rw [show defect = _ from rfl, integralSpecialization_add, integralSpecialization_scale, eq] at atT
        change 0 + (-2 : Int) * integralSpecialization u t = 0 at atT
        omega
      · exact ite_eq_right ht

/-- If both boundary lattices are saturated at two at a cutoff, the
canonical classes have the same filtration test over the two fields. -/
theorem modTwoClassAbove_iff_rational_of_saturated (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (upper : upperBoundariesSaturatedAtTwo b.word cutoff) (lower : lowerBoundariesSaturatedAtTwo b.word cutoff) :
    Reduction.canonicalClassAbove b cutoff ↔ rationalCanonicalClassAbove b cutoff :=
  ⟨rationalClassAbove_of_modTwo_of_upper_saturated b cutoff upper,
    modTwoClassAbove_of_rational_of_lower_saturated b knot cutoff lower⟩

end Jones.Khovanov.RationalBarNatan
