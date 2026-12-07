import Proofs.KhovanovRationalFilteredPivot

/-! Polynomial cochains presented as finite families of filtration slices.
The polynomial parameter acts by shifting the slice index down by one. -/

namespace Jones.Khovanov.RationalFiltration

variable {α β γ : Type} {weight : α → Int} {target : β → Int}

/-- The slice at p has support only on coordinates of weight at least p.
A common lower bound gives finite support in powers of H when the
index type is finite. -/
@[ext] structure FilteredSlices (weight : α → Int) where
  slice : Int → Cochain α
  supported : ∀ p, Filtered weight p (slice p)
  bounded : ∃ lower, ∀ p < lower, slice p = zero

namespace FilteredSlices

def zeroSlices (weight : α → Int) : FilteredSlices weight :=
  ⟨fun _ => zero, fun _ _ _ => rfl, ⟨0, fun _ _ => rfl⟩⟩

def addSlices (u v : FilteredSlices weight) : FilteredSlices weight where
  slice p := add (u.slice p) (v.slice p)
  supported p t ht := by
    change u.slice p t + v.slice p t = 0
    rw [u.supported p t ht, v.supported p t ht, Rat.zero_add]
  bounded := by
    obtain ⟨pu, hu⟩ := u.bounded
    obtain ⟨pv, hv⟩ := v.bounded
    refine ⟨min pu pv, fun p hp => ?_⟩
    rw [hu p (by omega), hv p (by omega), add_zero]

def subScaled (u : FilteredSlices weight) (a : Rat) (v : FilteredSlices weight) : FilteredSlices weight where
  slice p := sub (u.slice p) (scale a (v.slice p))
  supported p t ht := by
    change u.slice p t - a * v.slice p t = 0
    rw [u.supported p t ht, v.supported p t ht, Rat.mul_zero, Rat.sub_self]
  bounded := by
    obtain ⟨pu, hu⟩ := u.bounded
    obtain ⟨pv, hv⟩ := v.bounded
    refine ⟨min pu pv, fun p hp => ?_⟩
    rw [hu p (by omega), hv p (by omega)]
    funext t
    change (0 : Rat) - a * 0 = 0
    rw [Rat.mul_zero, Rat.sub_self]

def mulH (v : FilteredSlices weight) : FilteredSlices weight where
  slice p := v.slice (p + 1)
  supported p t below := v.supported (p + 1) t (by omega)
  bounded := by
    obtain ⟨lower, bound⟩ := v.bounded
    exact ⟨lower - 1, fun p h => bound (p + 1) (by omega)⟩

/-- Apply a filtration-preserving map to every slice. -/
def map (f : Linear α β) (filtered : RaisesBy weight target 0 f)
    (v : FilteredSlices weight) : FilteredSlices target where
  slice p := f (v.slice p)
  supported p := by simpa only [Int.add_zero] using filtered p (v.slice p) (v.supported p)
  bounded := by
    obtain ⟨lower, bound⟩ := v.bounded
    exact ⟨lower, fun p h => (congrArg f.map (bound p h)).trans f.map_zero⟩

theorem map_mulH (f : Linear α β) (filtered : RaisesBy weight target 0 f) (v : FilteredSlices weight) :
    map f filtered (v.mulH) = (map f filtered v).mulH := rfl

theorem map_addSlices (f : Linear α β) (filtered : RaisesBy weight target 0 f) (u v : FilteredSlices weight) :
    map f filtered (addSlices u v) = addSlices (map f filtered u) (map f filtered v) :=
  FilteredSlices.ext (funext fun p => f.map_add (u.slice p) (v.slice p))

/-- Read the kth coefficient in a basis coordinate. -/
def coeff (v : FilteredSlices weight) (k : Nat) (t : α) : Rat :=
  v.slice (weight t - k) t

theorem coeff_injective : Function.Injective (coeff (weight := weight)) := by
  intro u v same
  apply FilteredSlices.ext
  funext p t
  by_cases below : weight t < p
  · rw [u.supported p t below, v.supported p t below]
  · have index : weight t - ((weight t - p).toNat : Int) = p := by omega
    have eq := congrFun (congrFun same (weight t - p).toNat) t
    change u.slice (weight t - ((weight t - p).toNat : Int)) t =
      v.slice (weight t - ((weight t - p).toNat : Int)) t at eq
    simpa only [index] using eq

theorem coeff_mulH_zero (v : FilteredSlices weight) (t : α) : v.mulH.coeff 0 t = 0 := by
  change v.slice (weight t - (0 : Nat) + 1) t = 0
  exact v.supported _ t (by omega)

theorem coeff_mulH_succ (v : FilteredSlices weight) (k : Nat) (t : α) :
    v.mulH.coeff (k + 1) t = v.coeff k t := by
  change v.slice (weight t - ((k + 1 : Nat) : Int) + 1) t = v.slice (weight t - (k : Int)) t
  rw [show weight t - ((k + 1 : Nat) : Int) + 1 = weight t - (k : Int) by omega]

/-- Reindex polynomial coefficients to the filtration slices. -/
def ofCoefficients (weight : α → Int) (coefficients : Nat → Cochain α)
    (finite : ∃ cutoff, ∀ k ≥ cutoff, coefficients k = zero)
    (lowerBound : ∃ lower, ∀ t, lower ≤ weight t) : FilteredSlices weight where
  slice p t := if p ≤ weight t then coefficients (weight t - p).toNat t else 0
  supported p t below := ite_eq_right (by omega)
  bounded := by
    obtain ⟨cutoff, bounded⟩ := finite
    obtain ⟨lower, lowerBound⟩ := lowerBound
    refine ⟨lower - cutoff, fun p hp => ?_⟩
    funext t
    have boundAtCoordinate := lowerBound t
    rw [ite_eq_left (show p ≤ weight t by omega), bounded _ (by omega)]

theorem coeff_ofCoefficients (weight : α → Int) (coefficients : Nat → Cochain α)
    (finite : ∃ cutoff, ∀ k ≥ cutoff, coefficients k = zero)
    (lowerBound : ∃ lower, ∀ t, lower ≤ weight t) :
    (ofCoefficients weight coefficients finite lowerBound).coeff = coefficients := by
  funext k t
  change (if weight t - (k : Int) ≤ weight t then coefficients (weight t - (weight t - k)).toNat t else 0) = _
  rw [ite_eq_left (by omega), show (weight t - (weight t - k)).toNat = k by omega]

theorem coeff_finite (v : FilteredSlices weight) (upperBound : ∃ upper, ∀ t, weight t ≤ upper) :
    ∃ cutoff, ∀ k ≥ cutoff, v.coeff k = zero := by
  obtain ⟨upper, hu⟩ := upperBound
  obtain ⟨lower, hl⟩ := v.bounded
  refine ⟨(upper - lower + 1).toNat, fun k hk => ?_⟩
  funext t
  have above := hu t
  exact congrFun (hl (weight t - k) (by omega)) t

/-- A map whose matrix has a single weight shift reads just one
coefficient from the source at each target weight. -/
theorem apply_slice_of_columns [DecidableEq α] (basis : List α) (complete : ∀ s, s ∈ basis)
    (nodup : basis.Nodup) (f : Linear α β) (shift : Nat)
    (columns : ∀ s t, target t ≠ weight s + (shift : Int) → f (basisVector s) t = 0)
    (v : FilteredSlices weight) (k : Nat) (t : β) :
    f (v.slice (target t - k)) t =
      if shift ≤ k then f (v.coeff (k - shift)) t else 0 := by
  have sliceAt (s : α) (same : target t = weight s + (shift : Int)) :
      v.slice (target t - k) s = if shift ≤ k then v.coeff (k - shift) s else 0 := by
    split
    next h =>
      have index : target t - (k : Int) = weight s - ((k - shift : Nat) : Int) := by omega
      rw [index]
      rfl
    next h => exact v.supported _ s (by omega)
  rw [f.by_columns basis complete nodup, f.by_columns basis complete nodup (v.coeff (k - shift))]
  by_cases enough : shift ≤ k
  · rw [ite_eq_left enough]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    by_cases same : target t = weight s + (shift : Int)
    · rw [sliceAt s same, ite_eq_left enough]
    · rw [columns s t same, Rat.mul_zero, Rat.mul_zero]
  · rw [ite_eq_right enough]
    apply sum_rat_eq_zero_of_terms
    intro s _
    by_cases same : target t = weight s + (shift : Int)
    · rw [sliceAt s same, ite_eq_right enough, Rat.zero_mul]
    · rw [columns s t same, Rat.mul_zero]

end FilteredSlices

namespace Pivot

variable [DecidableEq α] {d : Linear α} (e : Pivot d)
variable (least : RaisesBy weight weight (weight e.target - weight e.source) d)

include least

/-- The pivot decomposition also holds for polynomial cochains and is
compatible with multiplication by H. -/
theorem slices_split (square : ∀ v, d (d v) = zero) (v : FilteredSlices weight) :
    FilteredSlices.addSlices
      (FilteredSlices.map e.inclusion (e.inclusion_preserves least)
        (FilteredSlices.map e.retraction (e.retraction_preserves least) v))
      (FilteredSlices.map e.writePair (e.writePair_preserves least)
        (FilteredSlices.map e.readPair (e.readPair_preserves least) v)) = v :=
  FilteredSlices.ext (funext fun p => e.split_identity square (v.slice p))

omit least

theorem pairDifferential_preserves (ordered : weight e.source ≤ weight e.target) :
    RaisesBy (e.pairWeight weight) (e.pairWeight weight) 0 e.pairDifferential := by
  intro p v hv t h
  cases t
  · rfl
  · change v false * e.entry = 0
    change weight e.target < p + 0 at h
    rw [hv false (show weight e.source < p by omega), Rat.zero_mul]

/-- In the usual polynomial coefficients the isolated differential
is multiplication by the pivot coefficient times H to the gap. -/
theorem pairDifferential_coeff (ordered : weight e.source ≤ weight e.target)
    (v : FilteredSlices (e.pairWeight weight)) (k : Nat) :
    (FilteredSlices.map e.pairDifferential (e.pairDifferential_preserves ordered) v).coeff k true =
      if (weight e.target - weight e.source).toNat ≤ k then
        v.coeff (k - (weight e.target - weight e.source).toNat) false * e.entry
      else 0 := by
  change v.slice (weight e.target - (k : Int)) false * e.entry = _
  split
  next h =>
    have index : weight e.target - (k : Int) =
        weight e.source - ((k - (weight e.target - weight e.source).toNat : Nat) : Int) := by omega
    rw [index]
    rfl
  next h =>
    have vanish := v.supported (weight e.target - (k : Int)) false
      (show weight e.source < weight e.target - (k : Int) by omega)
    rw [vanish, Rat.zero_mul]

end Pivot

end Jones.Khovanov.RationalFiltration
