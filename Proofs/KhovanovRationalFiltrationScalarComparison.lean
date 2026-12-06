import Proofs.KhovanovRationalCanonicalBounds

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube
open IntegralIdempotents (canonicalVector canonicalVector_modTwo canonicalCoordinate canonicalCoordinate_modTwo)
open BarNatanConjugation (monomialComplex monomialClass monomialCoefficient)
open UnreducedCube (parity parity_add parity_mul eq_twice_of_parity_false)

variable {n : Nat} {word : BraidWord n}

def integralSupportedAbove (cutoff : Int) (z : State word → Int) : Prop :=
  ∀ t, t.bidegree.2 < cutoff → z t = 0

/-- Saturation at two of the boundaries of the integral subcomplex
in quantum filtration at least `cutoff`. -/
def upperBoundariesSaturatedAtTwo (word : BraidWord n) (cutoff : Int) : Prop :=
  ∀ u v : State word → Int, integralSupportedAbove cutoff v →
    integralSpecialization v = (fun t => 2 * u t) →
    ∃ w, integralSupportedAbove cutoff w ∧ integralSpecialization w = u

private theorem lift_high_modTwo_cycle (cutoff : Int) (sat : upperBoundariesSaturatedAtTwo word cutoff)
    (z : (monomialComplex word).Cycle) (high : ∀ t : State word, t.bidegree.2 < cutoff → z.val t = false) :
    ∃ u : State word → Int, integralSupportedAbove cutoff u ∧
      integralSpecialization u = (fun _ => 0) ∧ ReducedScalars.modTwo u = z.val := by
  let w := ReducedScalars.binaryLift z.val
  have reduction : ReducedScalars.modTwo w = z.val := ReducedScalars.modTwo_binaryLift _
  have wHigh : integralSupportedAbove cutoff w := by
    intro t ht
    unfold w ReducedScalars.binaryLift
    rw [high t ht]
    rfl
  have even : ReducedScalars.modTwo (integralSpecialization w) = Pivot.zero := by
    rw [modTwo_integralSpecialization, reduction]
    exact z.property
  let half (t : State word) := integralSpecialization w t / 2
  have twice : integralSpecialization w = fun t => 2 * half t :=
    funext fun t => eq_twice_of_parity_false (congrFun even t)
  obtain ⟨v,vHigh,preimage⟩ := sat half w wHigh twice
  refine ⟨fun t => w t + (-2 : Int) * v t, ?_, ?_, ?_⟩
  · intro t ht
    change w t + (-2 : Int) * v t = 0
    rw [wHigh t ht, vHigh t ht]
    rfl
  · rw [integralSpecialization_add, integralSpecialization_scale, twice, preimage]
    funext t
    change 2 * half t + (-2 : Int) * half t = 0
    omega
  · funext t
    change parity (w t + (-2 : Int) * v t) = z.val t
    rw [parity_add, parity_mul, show parity (-2) = false by decide, Bool.false_and, Bool.xor_false]
    exact congrFun reduction t

/-- An integral cycle of odd canonical coefficient represents a
nonzero rational class in the same quantum filtration. -/
theorem rationalClassAbove_of_odd_integral_cycle (b : Braid) (cutoff : Int) (u : State b.word → Int)
    (closed : integralSpecialization u = fun _ => 0) (high : integralSupportedAbove cutoff u)
    (odd : parity (canonicalCoordinate b.word u) = true) : rationalCanonicalClassAbove b cutoff := by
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
    have vanishes : canonicalCoordinate b.word u = 0 := Rat.intCast_inj.mp eval
    rw [vanishes] at odd
    contradiction

/-- Saturation in the upper subcomplex lifts a filtered binary
canonical representative to an integral cycle of odd coefficient. -/
theorem rationalClassAbove_of_modTwo_of_upper_saturated (b : Braid) (cutoff : Int)
    (sat : upperBoundariesSaturatedAtTwo b.word cutoff) (high : Reduction.canonicalClassAbove b cutoff) :
    rationalCanonicalClassAbove b cutoff := by
  obtain ⟨z,zHigh,rep⟩ := high
  obtain ⟨u,uHigh,closed,lift⟩ := lift_high_modTwo_cycle cutoff sat z zHigh
  apply rationalClassAbove_of_odd_integral_cycle b cutoff u closed uHigh
  rw [canonicalCoordinate_modTwo, lift]
  change monomialCoefficient b (Quotient.mk _ z) = true
  rw [rep, BarNatanConjugation.monomialCoefficient_class]

/-- Keep coordinates strictly below the cutoff, as representatives
of the quotient by the upper quantum subcomplex. -/
def projectBelow (cutoff : Int) (v : State word → Int) (t : State word) : Int :=
  if t.bidegree.2 < cutoff then v t else 0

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

private theorem odd_boundary_multiple {α : Type} {d : (α → Int) → α → Int}
    (sat : IntegralRank.SaturatedAtTwo d) (target : α → Int) (a : Int) (ne : a ≠ 0) (v : α → Int)
    (boundary : d v = fun t => a * target t) :
    ∃ odd : Int, parity odd = true ∧ ∃ w : α → Int, d w = fun t => odd * target t := by
  suffices ∀ k (m : Int), m.natAbs = k → m ≠ 0 → ∀ u : α → Int, d u = (fun t => m * target t) →
      ∃ odd : Int, parity odd = true ∧ ∃ w : α → Int, d w = fun t => odd * target t from
    this _ a rfl ne v boundary
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro m size nonzero u eq
    by_cases odd : parity m = true
    · exact ⟨m,odd,u,eq⟩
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
      obtain ⟨half,hhalf⟩ := sat (fun t => m / 2 * target t) u even
      exact ih _ shrink _ rfl halfNonzero half hhalf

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

/-- Saturation at two in the quotient by the upper subcomplex lets
a rational canonical representative give a binary one at the same cutoff. -/
theorem modTwoClassAbove_of_rational_of_lower_saturated (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (sat : lowerBoundariesSaturatedAtTwo b.word cutoff)
    (high : rationalCanonicalClassAbove b cutoff) : Reduction.canonicalClassAbove b cutoff := by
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
  have boundary : projectBelow cutoff (integralSpecialization w) =
      fun t => m * projectBelow cutoff (canonicalVector b.word) t := by
    funext t
    by_cases ht : t.bidegree.2 < cutoff
    · simp only [projectBelow, ht, ite_true]
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_mul, ← low t ht]
      exact congrFun scaled t
    · simp [projectBelow, ht]
  obtain ⟨m',odd,u,hu⟩ := odd_boundary_multiple sat _ m mNonzero w boundary
  apply modTwoClassAbove_of_low_boundary b knot cutoff (ReducedScalars.modTwo u)
  intro t ht
  have atT := congrFun hu t
  simp only [projectBelow, ht, ite_true] at atT
  have reduced := congrArg parity atT
  rw [parity_mul, odd, Bool.true_and] at reduced
  exact (congrFun (modTwo_integralSpecialization u) t).symm.trans reduced

/-- If both boundary lattices are saturated at two at a cutoff, the
canonical classes have the same filtration test over the two fields. -/
theorem modTwoClassAbove_iff_rational_of_saturated (b : Braid) (knot : IsKnot b) (cutoff : Int)
    (upper : upperBoundariesSaturatedAtTwo b.word cutoff) (lower : lowerBoundariesSaturatedAtTwo b.word cutoff) :
    Reduction.canonicalClassAbove b cutoff ↔ rationalCanonicalClassAbove b cutoff :=
  ⟨rationalClassAbove_of_modTwo_of_upper_saturated b cutoff upper,
    modTwoClassAbove_of_rational_of_lower_saturated b knot cutoff lower⟩

end Jones.Khovanov.RationalBarNatan
