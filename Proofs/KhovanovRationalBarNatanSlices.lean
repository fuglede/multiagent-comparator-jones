import Proofs.KhovanovRationalBarNatanPolynomial
import Proofs.KhovanovRationalFilteredDecomposition

/-! The concrete polynomial Bar–Natan complex is the filtered slice
complex of the signed specialization at H = 1. -/

namespace Jones.Khovanov.RationalBarNatan

open RationalFiltration
open UnreducedCube (rationalReducedCorrection)
open PolynomialCochain (subScaled differential)

variable {n : Nat} {word : BraidWord n}

/-- Dividing the state quantum degree by two makes H shift the slice
index by one. The ordinary and correction edges shift this weight by
zero and one, respectively. -/
def sliceWeight (s : ConcreteCube.State word) : Int := s.bidegree.2 / 2

def specializedDifferential (word : BraidWord n) : Linear (ConcreteCube.State word) :=
  (ReducedScalars.rationalLinear word).plus (rationalReducedCorrection word)

private theorem ordinaryColumn_support (s t : ConcreteCube.State word)
    (away : t.bidegree ≠ (s.bidegree.1 + 1, s.bidegree.2)) :
    ReducedScalars.rationalLinear word (basisVector s) t = 0 := by
  apply ReducedScalars.rationalDifferential_supported (degree := s.bidegree) _ t away
  intro u different
  have ne : u ≠ s := fun same => different (congrArg ConcreteCube.State.bidegree same)
  simp [basisVector, ne]

private theorem correctionColumn_support (s t : ConcreteCube.State word)
    (away : t.bidegree ≠ (s.bidegree.1 + 1, s.bidegree.2 + 2)) :
    rationalReducedCorrection word (basisVector s) t = 0 := by
  apply UnreducedCube.rationalReducedCorrection_supported (degree := s.bidegree) _ t away
  intro u different
  have ne : u ≠ s := fun same => different (congrArg ConcreteCube.State.bidegree same)
  simp [basisVector, ne]

theorem ordinaryColumn_weight (s t : ConcreteCube.State word) (away : sliceWeight t ≠ sliceWeight s) :
    ReducedScalars.rationalLinear word (basisVector s) t = 0 :=
  ordinaryColumn_support s t (fun h => by
    have q := congrArg Prod.snd h
    change t.bidegree.2 = s.bidegree.2 at q
    exact away (congrArg (fun r : Int => r / 2) q))

theorem correctionColumn_weight (s t : ConcreteCube.State word) (away : sliceWeight t ≠ sliceWeight s + 1) :
    rationalReducedCorrection word (basisVector s) t = 0 := by
  apply correctionColumn_support s t
  intro h
  have q := congrArg Prod.snd h
  apply away
  unfold sliceWeight
  change t.bidegree.2 = s.bidegree.2 + 2 at q
  omega

theorem specializedDifferential_preserves :
    RaisesBy (sliceWeight (word := word)) sliceWeight 0 (specializedDifferential word) := by
  apply (raisesBy_iff_columns (ConcreteCube.states word) ConcreteCube.mem_states (ConcreteCube.states_nodup word)).mpr
  intro s t below
  change ReducedScalars.rationalLinear word (basisVector s) t +
    rationalReducedCorrection word (basisVector s) t = 0
  rw [ordinaryColumn_weight s t (by omega), correctionColumn_weight s t (by omega), Rat.zero_add]

theorem specializedDifferential_square (v : Cochain (ConcreteCube.State word)) :
    specializedDifferential word (specializedDifferential word v) = zero := by
  let d := ReducedScalars.rationalLinear word
  let δ := rationalReducedCorrection word
  change add (d (add (d v) (δ v))) (δ (add (d v) (δ v))) = zero
  have twice : d (d v) = zero := ReducedScalars.rationalDifferential_square v
  have correctionTwice : δ (δ v) = zero := UnreducedCube.rationalReducedCorrection_square v
  have leftZero (u : Cochain (ConcreteCube.State word)) : add zero u = u :=
    funext (fun t => Rat.zero_add (u t))
  rw [d.map_add, δ.map_add, twice, correctionTwice, leftZero, add_zero]
  exact UnreducedCube.reducedCorrection_anticommutes v

theorem specializedDifferential_graded :
    GradedStep (fun s : ConcreteCube.State word => s.bidegree.1) (fun s => s.bidegree.1) 1
      (specializedDifferential word) := by
  apply GradedStep.ofColumns (ConcreteCube.states word) ConcreteCube.mem_states (ConcreteCube.states_nodup word)
  intro s t away
  change ReducedScalars.rationalLinear word (basisVector s) t +
    rationalReducedCorrection word (basisVector s) t = 0
  rw [ordinaryColumn_support s t (fun h => away (congrArg Prod.fst h)),
    correctionColumn_support s t (fun h => away (congrArg Prod.fst h)), Rat.zero_add]

/-- Every concrete polynomial braid complex has a finite sequence of
filtered pivot splits down to a zero differential. -/
theorem exists_concreteFilteredDecomposition (word : BraidWord n) :
    Nonempty (FilteredDecomposition sliceWeight (specializedDifferential word)) :=
  exists_filteredDecomposition (ConcreteCube.states word) ConcreteCube.mem_states
    (ConcreteCube.states_nodup word) sliceWeight (fun s => s.bidegree.1) (specializedDifferential word)
    specializedDifferential_square specializedDifferential_graded specializedDifferential_preserves

private theorem sliceWeight_bounds (word : BraidWord n) :
    ∃ lower upper : Int, ∀ s : ConcreteCube.State word, lower ≤ sliceWeight s ∧ sliceWeight s ≤ upper := by
  have bounds (ls : List (ConcreteCube.State word)) :
      ∃ lower upper : Int, ∀ s ∈ ls, lower ≤ sliceWeight s ∧ sliceWeight s ≤ upper := by
    induction ls with
    | nil => exact ⟨0, 0, by simp⟩
    | cons t rest ih =>
      obtain ⟨lo, hi, bounds⟩ := ih
      refine ⟨min lo (sliceWeight t), max hi (sliceWeight t), ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · obtain ⟨_, _⟩ := bounds s hs
        omega
  obtain ⟨lo, hi, bound⟩ := bounds (ConcreteCube.states word)
  exact ⟨lo, hi, fun s => bound s (ConcreteCube.mem_states s)⟩

private theorem sliceWeight_lower (word : BraidWord n) : ∃ lower, ∀ s : ConcreteCube.State word, lower ≤ sliceWeight s := by
  obtain ⟨lo, _, bound⟩ := sliceWeight_bounds word
  exact ⟨lo, fun s => (bound s).1⟩

private theorem sliceWeight_upper (word : BraidWord n) : ∃ upper, ∀ s : ConcreteCube.State word, sliceWeight s ≤ upper := by
  obtain ⟨_, hi, bound⟩ := sliceWeight_bounds word
  exact ⟨hi, fun s => (bound s).2⟩

/-- Arrange concrete polynomial cochain coordinates by their weight
after the power of H has been subtracted. -/
def toSlices (v : PolynomialCochain word) : FilteredSlices (sliceWeight (word := word)) :=
  FilteredSlices.ofCoefficients sliceWeight v.coeff v.finite (sliceWeight_lower word)

def fromSlices (v : FilteredSlices (sliceWeight (word := word))) : PolynomialCochain word :=
  ⟨v.coeff, v.coeff_finite (sliceWeight_upper word)⟩

@[simp] theorem toSlices_coeff (v : PolynomialCochain word) : (toSlices v).coeff = v.coeff :=
  FilteredSlices.coeff_ofCoefficients sliceWeight v.coeff v.finite (sliceWeight_lower word)

@[simp] theorem fromSlices_toSlices (v : PolynomialCochain word) : fromSlices (toSlices v) = v :=
  PolynomialCochain.ext (toSlices_coeff v)

@[simp] theorem toSlices_fromSlices (v : FilteredSlices (sliceWeight (word := word))) : toSlices (fromSlices v) = v :=
  FilteredSlices.coeff_injective (toSlices_coeff (fromSlices v))

theorem toSlices_subScaled (u v : PolynomialCochain word) (a : Rat) :
    toSlices (subScaled u a v) = (toSlices u).subScaled a (toSlices v) := by
  apply FilteredSlices.coeff_injective
  funext k t
  change (toSlices (subScaled u a v)).coeff k t =
    (toSlices u).coeff k t - a * (toSlices v).coeff k t
  rw [toSlices_coeff, toSlices_coeff, toSlices_coeff]
  rfl

theorem toSlices_mulH (v : PolynomialCochain word) :
    toSlices (PolynomialCochain.mulH v) = (toSlices v).mulH := by
  apply FilteredSlices.coeff_injective
  funext k t
  rw [toSlices_coeff]
  cases k with
  | zero => exact (FilteredSlices.coeff_mulH_zero _ _).symm
  | succ k => rw [FilteredSlices.coeff_mulH_succ, toSlices_coeff]; rfl

/-- The specialization at H = 1 acts independently on each slice.
Reindexing back recovers exactly the checked signed polynomial differential. -/
theorem toSlices_differential (v : PolynomialCochain word) :
    toSlices (differential v) =
      FilteredSlices.map (specializedDifferential word) specializedDifferential_preserves (toSlices v) := by
  apply FilteredSlices.coeff_injective
  funext k t
  let x := toSlices v
  rw [toSlices_coeff]
  change (differential v).coeff k t =
    ReducedScalars.rationalLinear word (x.slice (sliceWeight t - k)) t +
      rationalReducedCorrection word (x.slice (sliceWeight t - k)) t
  have ordinary := FilteredSlices.apply_slice_of_columns (ConcreteCube.states word)
    ConcreteCube.mem_states (ConcreteCube.states_nodup word) (ReducedScalars.rationalLinear word) 0
    (target := sliceWeight) (fun s t away => ordinaryColumn_weight s t (by simpa using away)) x k t
  have correction := FilteredSlices.apply_slice_of_columns (ConcreteCube.states word)
    ConcreteCube.mem_states (ConcreteCube.states_nodup word) (rationalReducedCorrection word) 1
    (target := sliceWeight) (fun s t away => correctionColumn_weight s t away) x k t
  rw [ordinary, correction, ite_eq_left (Nat.zero_le k), Nat.sub_zero]
  have agrees : x.coeff = v.coeff := toSlices_coeff v
  rw [agrees]
  cases k with
  | zero =>
    rw [ite_eq_right (by omega)]
    exact (Rat.add_zero _).symm
  | succ k =>
    rw [ite_eq_left (by omega), Nat.add_sub_cancel]
    rfl

end Jones.Khovanov.RationalBarNatan
