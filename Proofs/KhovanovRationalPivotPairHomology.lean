import Proofs.KhovanovRationalSliceComplex
import Proofs.KhovanovRationalHomologySplit

/-! A least-gap pivot contributes one cyclic H-power summand to
polynomial homology. The coordinates retain the target coefficients
strictly below the gap. -/

namespace Jones.Khovanov.RationalFiltration.Pivot

open RationalHomology (Complex LinearCoordinates)

variable {α : Type} [DecidableEq α] {d : Linear α} (e : Pivot d) {weight : α → Int}

def gap (e : Pivot d) (weight : α → Int) : Nat := (weight e.target - weight e.source).toNat

theorem pairDifferential_square (v : Cochain Bool) : e.pairDifferential (e.pairDifferential v) = zero := by
  funext t
  cases t
  · rfl
  · exact Rat.zero_mul _

variable (ordered : weight e.source ≤ weight e.target)

abbrev pairComplex :=
  FilteredSlices.complex (e.pairWeight weight) e.pairDifferential
    (e.pairDifferential_preserves ordered) e.pairDifferential_square

abbrev pairMultiplicationH :=
  FilteredSlices.multiplicationH e.pairDifferential (e.pairDifferential_preserves ordered) e.pairDifferential_square

private theorem cycle_source_zero (z : (e.pairComplex ordered).Cycle) (k : Nat) :
    (z.val : FilteredSlices (e.pairWeight weight)).coeff k false = 0 := by
  let v : FilteredSlices (e.pairWeight weight) := z.val
  have closed := congrArg (fun w : FilteredSlices (e.pairWeight weight) =>
    w.coeff (k + e.gap weight) true) z.property
  change (FilteredSlices.map e.pairDifferential (e.pairDifferential_preserves ordered) v).coeff
    (k + e.gap weight) true = 0 at closed
  rw [e.pairDifferential_coeff ordered] at closed
  change (if e.gap weight ≤ k + e.gap weight then
    v.coeff (k + e.gap weight - e.gap weight) false * e.entry else 0) = 0 at closed
  rw [ite_eq_left (by omega), Nat.add_sub_cancel] at closed
  exact (Rat.mul_eq_zero.mp closed).resolve_right e.nonzero

private def cycleCoordinates (z : (e.pairComplex ordered).Cycle) (k : Fin (e.gap weight)) : Rat :=
  (z.val : FilteredSlices (e.pairWeight weight)).coeff k true

private theorem pairWeight_lower : ∃ lower, ∀ b, lower ≤ e.pairWeight weight b := by
  refine ⟨min (weight e.source) (weight e.target), fun b => ?_⟩
  cases b
  · exact Int.min_le_left _ _
  · exact Int.min_le_right _ _

private theorem pairWeight_upper : ∃ upper, ∀ b, e.pairWeight weight b ≤ upper := by
  refine ⟨max (weight e.source) (weight e.target), fun b => ?_⟩
  cases b
  · exact Int.le_max_left _ _
  · exact Int.le_max_right _ _

private theorem cycleCoordinates_eq_iff (z w : (e.pairComplex ordered).Cycle) :
    e.cycleCoordinates ordered z = e.cycleCoordinates ordered w ↔
      (e.pairComplex ordered).BoundaryRel z w := by
  let B := e.pairComplex ordered
  let b : FilteredSlices (e.pairWeight weight) := B.sub z.val w.val
  have source (k : Nat) : b.coeff k false = 0 := by
    change (z.val : FilteredSlices (e.pairWeight weight)).coeff k false -
      1 * (w.val : FilteredSlices (e.pairWeight weight)).coeff k false = 0
    rw [e.cycle_source_zero ordered z, e.cycle_source_zero ordered w, Rat.mul_zero, Rat.sub_self]
  have low : (∀ k : Fin (e.gap weight), b.coeff k true = 0) ↔
      e.cycleCoordinates ordered z = e.cycleCoordinates ordered w := by
    constructor
    · intro vanishes
      funext k
      have atK := vanishes k
      change e.cycleCoordinates ordered z k - 1 * e.cycleCoordinates ordered w k = 0 at atK
      rw [Rat.one_mul] at atK
      exact Rat.sub_add_cancel.symm.trans (by rw [atK, Rat.zero_add])
    · intro same k
      change e.cycleCoordinates ordered z k - 1 * e.cycleCoordinates ordered w k = 0
      rw [same, Rat.one_mul, Rat.sub_self]
  rw [← low]
  constructor
  · intro vanish
    let coefficients (k : Nat) : Cochain Bool
      | false => b.coeff (k + e.gap weight) true / e.entry
      | true => 0
    have finite : ∃ cutoff, ∀ k ≥ cutoff, coefficients k = zero := by
      obtain ⟨cutoff, bounded⟩ := b.coeff_finite (e.pairWeight_upper (weight := weight))
      refine ⟨cutoff, fun k hk => ?_⟩
      funext t
      cases t
      · change b.coeff (k + e.gap weight) true / e.entry = 0
        rw [bounded (k + e.gap weight) (by omega), Rat.div_def]
        exact Rat.zero_mul _
      · rfl
    let u := FilteredSlices.ofCoefficients (e.pairWeight weight) coefficients finite e.pairWeight_lower
    refine ⟨u, FilteredSlices.coeff_injective ?_⟩
    funext k t
    change (FilteredSlices.map e.pairDifferential (e.pairDifferential_preserves ordered) u).coeff k t = b.coeff k t
    cases t
    · exact (source k).symm
    · rw [e.pairDifferential_coeff ordered]
      change (if e.gap weight ≤ k then u.coeff (k - e.gap weight) false * e.entry else 0) = b.coeff k true
      split
      next h =>
        have read := FilteredSlices.coeff_ofCoefficients (e.pairWeight weight) coefficients finite e.pairWeight_lower
        change u.coeff = coefficients at read
        rw [read]
        change (b.coeff (k - e.gap weight + e.gap weight) true / e.entry) * e.entry = b.coeff k true
        rw [Nat.sub_add_cancel h, Rat.div_mul_cancel (show e.entry ≠ 0 from e.nonzero)]
      next h => exact (vanish ⟨k, by omega⟩).symm
  · rintro ⟨u, hu⟩ k
    change FilteredSlices (e.pairWeight weight) at u
    change FilteredSlices.map e.pairDifferential (e.pairDifferential_preserves ordered)
      (u : FilteredSlices (e.pairWeight weight)) = b at hu
    rw [← hu, e.pairDifferential_coeff ordered]
    exact ite_eq_right (show ¬ e.gap weight ≤ k.val by omega)

/-- The homology of a pivot pair of gap g has one coordinate at each
power below g, even in the unit-pivot case g = 0. -/
def pairHomologyCoordinates :
    LinearCoordinates (e.pairComplex ordered).Homology (Fin (e.gap weight))
      (e.pairComplex ordered).combineClasses where
  read := Quotient.lift (e.cycleCoordinates ordered) (fun u v h => (e.cycleCoordinates_eq_iff ordered u v).mpr h)
  injective := by
    intro x y
    refine Quotient.inductionOn₂ x y fun u v h => ?_
    exact ((e.pairComplex ordered).classOf_eq_iff u v).mpr ((e.cycleCoordinates_eq_iff ordered u v).mp h)
  surjective f := by
    let coefficients (k : Nat) : Cochain Bool
      | false => 0
      | true => if h : k < e.gap weight then f ⟨k,h⟩ else 0
    have finite : ∃ cutoff, ∀ k ≥ cutoff, coefficients k = zero := by
      refine ⟨e.gap weight, fun k h => ?_⟩
      funext t
      cases t
      · rfl
      · exact dite_eq_right (by omega)
    let v := FilteredSlices.ofCoefficients (e.pairWeight weight) coefficients finite e.pairWeight_lower
    have read := FilteredSlices.coeff_ofCoefficients (e.pairWeight weight) coefficients finite e.pairWeight_lower
    change v.coeff = coefficients at read
    have closed : (e.pairComplex ordered).d v = (e.pairComplex ordered).zero := by
      apply FilteredSlices.coeff_injective
      funext k t
      change (FilteredSlices.map e.pairDifferential (e.pairDifferential_preserves ordered) v).coeff k t = 0
      cases t
      · rfl
      · rw [e.pairDifferential_coeff ordered, read]
        split
        · exact Rat.zero_mul _
        · rfl
    refine ⟨(e.pairComplex ordered).classOf ⟨v,closed⟩, ?_⟩
    funext k
    change v.coeff k true = f k
    rw [read]
    exact dite_eq_left k.isLt
  read_combine x a y k := by
    refine Quotient.inductionOn₂ x y fun _ _ => ?_
    rfl

/-- Under these coordinates H acts by the truncated coefficient shift. -/
theorem pairHomologyCoordinates_mulH (h : (e.pairComplex ordered).Homology) (k : Fin (e.gap weight)) :
    (e.pairHomologyCoordinates ordered).read ((e.pairMultiplicationH ordered).homology h) k =
      if k.val = 0 then 0 else
        (e.pairHomologyCoordinates ordered).read h ⟨k.val - 1, by omega⟩ := by
  refine Quotient.inductionOn h fun z => ?_
  let v : FilteredSlices (e.pairWeight weight) := z.val
  change v.mulH.coeff k.val true = if k.val = 0 then 0 else v.coeff (k.val - 1) true
  cases hk : k.val with
  | zero => exact v.coeff_mulH_zero true
  | succ j =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    exact v.coeff_mulH_succ j true

end Jones.Khovanov.RationalFiltration.Pivot
