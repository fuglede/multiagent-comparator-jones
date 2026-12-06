import Proofs.KhovanovIntegralCanonicalClass
import Proofs.KhovanovRankFiveRationalDegrees
import Proofs.BarNatanBraidBounds

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube
open IntegralIdempotents (canonicalWeight canonicalVector canonicalCoordinate
  canonicalVector_off canonicalWeight_off canonicalCoordinate_canonicalVector
  canonicalCoordinate_integralSpecialization integralSpecialization_canonicalVector)
open BarNatanColoring (canonical)

variable {n : Nat} {word : BraidWord n}

noncomputable def canonicalCoordinateRat (word : BraidWord n) (v : State word → Rat) : Rat :=
  ((states word).map fun t => v t * (canonicalWeight word t : Rat)).sum

private theorem canonicalCoordinateRat_rationalize (v : State word → Int) :
    canonicalCoordinateRat word (rationalize v) = (canonicalCoordinate word v : Rat) := by
  unfold canonicalCoordinateRat canonicalCoordinate
  rw [IntegralRank.sum_intCast]
  simp only [Rat.intCast_mul, rationalize]

private theorem canonicalCoordinateRat_sub_scaled (u v : State word → Rat) (a : Rat) :
    canonicalCoordinateRat word (fun t => u t - a * v t) =
      canonicalCoordinateRat word u - a * canonicalCoordinateRat word v := by
  unfold canonicalCoordinateRat
  induction states word with
  | nil => simp [Rat.mul_zero, Rat.sub_self]
  | cons t ts ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]
    simp only [Rat.sub_eq_add_neg, Rat.add_mul,
      Rat.mul_add, Rat.neg_add, Rat.neg_mul, Rat.mul_assoc]
    ac_rfl

private theorem canonicalCoordinateRat_zero (word : BraidWord n) :
    canonicalCoordinateRat word (fun _ => 0) = 0 := by
  apply RationalFiltration.sum_rat_eq_zero_of_terms
  intro t _
  exact Rat.zero_mul _

private theorem canonicalCoordinateRat_scale (v : State word → Rat) (a : Rat) :
    canonicalCoordinateRat word (fun t => a * v t) = a * canonicalCoordinateRat word v := by
  have eq := canonicalCoordinateRat_sub_scaled (fun _ => 0) v (-a)
  simpa only [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.neg_neg, Rat.zero_add, canonicalCoordinateRat_zero] using eq

theorem canonicalCoordinateRat_boundary (v : State word → Rat) :
    canonicalCoordinateRat word (specializedDifferential word v) = 0 := by
  obtain ⟨a, nonzero, integral, lift⟩ := IntegralRank.clear_denominators (states word) mem_states v
  have lifted : canonicalCoordinateRat word (specializedDifferential word (rationalize integral)) = 0 := by
    rw [← rationalize_integralSpecialization, canonicalCoordinateRat_rationalize,
      canonicalCoordinate_integralSpecialization, Rat.intCast_zero]
  change rationalize integral = RationalFiltration.scale a v at lift
  rw [lift, (specializedDifferential word).map_scale] at lifted
  change canonicalCoordinateRat word (fun t => a * specializedDifferential word v t) = 0 at lifted
  rw [canonicalCoordinateRat_scale] at lifted
  exact (Rat.mul_eq_zero.mp lifted).resolve_left nonzero

noncomputable def canonicalCycle (word : BraidWord n) : (specializedComplex word).Cycle :=
  ⟨rationalize (canonicalVector word), by
    change specializedDifferential word _ = (fun _ => 0)
    rw [← rationalize_integralSpecialization, integralSpecialization_canonicalVector]
    funext t
    exact Rat.intCast_zero⟩

theorem canonicalCoordinateRat_cycle (word : BraidWord n) :
    canonicalCoordinateRat word (canonicalCycle word).val = 1 := by
  change canonicalCoordinateRat word (rationalize (canonicalVector word)) = 1
  rw [canonicalCoordinateRat_rationalize, canonicalCoordinate_canonicalVector]
  exact Rat.intCast_one

theorem canonicalCycle_nonzero (word : BraidWord n) :
    (specializedComplex word).classOf (canonicalCycle word) ≠ (specializedComplex word).zeroClass := by
  intro trivial
  obtain ⟨v,hv⟩ := ((specializedComplex word).classOf_eq_zero_iff _).mp trivial
  change specializedDifferential word v = _ at hv
  have off := canonicalCoordinateRat_boundary v
  rw [hv, canonicalCoordinateRat_cycle] at off
  exact (by decide : (1 : Rat) ≠ 0) off

theorem canonicalCoordinateRat_nonzero (b : Braid) (knot : IsKnot b) (z : (specializedComplex b.word).Cycle)
    (nonzero : (specializedComplex b.word).classOf z ≠ (specializedComplex b.word).zeroClass) :
    canonicalCoordinateRat b.word z.val ≠ 0 := by
  let C := specializedComplex b.word
  let w := canonicalCycle b.word
  obtain ⟨coords⟩ := specialized_hasRank_one b knot
  have unique (i : Fin 1) : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
  have readNonzero (u : C.Cycle) (h : C.classOf u ≠ C.zeroClass) : coords.read (C.classOf u) 0 ≠ 0 := by
    intro zero
    apply h
    apply coords.injective
    rw [coords.read_zeroClass]
    funext i
    rw [unique i]
    exact zero
  let a := coords.read (C.classOf z) 0 / coords.read (C.classOf w) 0
  have scaled : a * coords.read (C.classOf w) 0 = coords.read (C.classOf z) 0 :=
    Rat.div_mul_cancel (readNonzero w (canonicalCycle_nonzero _))
  have diffZero : C.classOf (C.combineCycles z a w) = C.zeroClass := by
    apply coords.injective
    rw [← C.combineClasses_classOf, coords.read_zeroClass]
    funext i
    rw [unique i, coords.read_combine, scaled, Rat.sub_self]
  obtain ⟨v,hv⟩ := (C.classOf_eq_zero_iff _).mp diffZero
  change specializedDifferential b.word v = (fun t => z.val t - a * w.val t) at hv
  have evaluate := canonicalCoordinateRat_boundary v
  rw [hv, canonicalCoordinateRat_sub_scaled (word := b.word) z.val w.val a] at evaluate
  change canonicalCoordinateRat b.word z.val - a * canonicalCoordinateRat b.word (canonicalCycle b.word).val = 0 at evaluate
  rw [canonicalCoordinateRat_cycle, Rat.mul_one] at evaluate
  intro zero
  rw [zero] at evaluate
  have aZero : a = 0 := by
    simpa only [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_add_cancel] using
      congrArg (fun r : Rat => r + a) evaluate.symm
  rw [aZero, Rat.zero_mul] at scaled
  exact readNonzero z nonzero scaled.symm

/-- The rational reduced Bar–Natan filtration level is between the
writhe minus the number of braid gaps and the writhe plus that number. -/
theorem rationalCanonicalLevel_writhe_bounds (b : Braid) (knot : IsKnot b) :
    writhe b.word - b.gaps ≤ rationalCanonicalLevel b knot ∧
      rationalCanonicalLevel b knot ≤ writhe b.word + b.gaps := by
  constructor
  · apply (rationalCanonicalClassAbove_iff b knot _).mp
    refine ⟨canonicalCycle b.word, ?_, canonicalCycle_nonzero b.word⟩
    intro t below
    have off : t.bits ≠ (canonical b.word).bits := fun same =>
      (Int.not_lt_of_ge (Reduction.canonical_resolution_degree t same).1) below
    change (canonicalVector b.word t : Rat) = 0
    rw [canonicalVector_off off, Rat.intCast_zero]
  · apply Int.le_of_not_gt
    intro exceeds
    obtain ⟨z, high, nonzero⟩ := (rationalCanonicalClassAbove_iff b knot _).mpr (Int.le_refl _)
    apply canonicalCoordinateRat_nonzero b knot z nonzero
    apply RationalFiltration.sum_rat_eq_zero_of_terms
    intro t _
    by_cases same : t.bits = (canonical b.word).bits
    · have off : z.val t = 0 := high t (Int.lt_of_le_of_lt (Reduction.canonical_resolution_degree t same).2 exceeds)
      rw [off, Rat.zero_mul]
    · rw [canonicalWeight_off same, Rat.intCast_zero, Rat.mul_zero]

/-- A braid whose writhe interval lies strictly between −8 and 8
cannot realize the narrow rational rank-five and rank-ten case. -/
theorem rank_five_rational_width_two_excluded_of_writhe (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (lo : Int)
    (narrow : ∀ q, (reducedComplex b.word).HasNonzeroClassInDegree State.bidegree q →
      lo ≤ q.2 - 2 * q.1 ∧ q.2 - 2 * q.1 ≤ lo + 2)
    (lower : -8 < writhe b.word - b.gaps) (upper : writhe b.word + b.gaps < 8) :
    ¬ ((reducedComplex b.word).HasRank 5 ∧ (unreducedComplex b.word).HasRank 10) := by
  rintro ⟨reducedRank,unreducedRank⟩
  obtain ⟨low,high⟩ := rationalCanonicalLevel_writhe_bounds b knot
  rcases rank_five_rational_width_two_filtration b knot unit reducedRank unreducedRank lo narrow with
    ⟨_,positive⟩ | ⟨_,negative⟩ <;> omega

end Jones.Khovanov.RationalBarNatan
