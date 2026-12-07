import Proofs.BarNatanReidemeisterThreeMonomial
import Proofs.BarNatanFilteredCycling

/-! The canonical Bar–Natan filtration is invariant under the adjacent braid relation. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree

open ConcreteCube SectorState
open ReidemeisterThreeSmoothing (Side)
open Jones.BarNatan.ReidemeisterThree (Chart Model Cochains)
open BarNatanBasepointCube (original canonical_basepoint canonicalAboveAt
  complexAt_original_d changeAt_original quantumDegreeAt_original)
open BarNatanBasisChange (changeCube)
open BarNatanConjugation (monomialComplex quantumFiltered)
open BarNatanCycling (knot_cycle canonical_cycle)
open Reduction (canonicalClassAbove)
open Pivot (Above Vector zero)

variable {n : Nat} {i j : Fin n} {w : BraidWord n}

private def atCanonical (side : Side) (v : Vector (SectorState i j side w .none)) : Prop :=
  sectorTensor v (canonicalSector side) = true

private theorem read_origin (adjacent : i.val+1 = j.val) (side : Side)
    (v : Vector (State (word i j side w))) :
    atCanonical side (readMonomial adjacent side v).origin ↔
      changeCube v (BarNatanColoring.canonical (word i j side w)) = true := by
  have eq := congrFun (tensor_restrict (i := i) (j := j) (w := w) (side := side) (s := .none) v)
    (canonicalSector side)
  change sectorTensor (v ∘ Subtype.val) (canonicalSector side) =
    changeCube v (BarNatanColoring.canonical (word i j side w)) at eq
  unfold atCanonical
  exact Iff.of_eq (congrArg (· = true) eq)

@[simp] private theorem readMonomial_zero (adjacent : i.val+1 = j.val) (side : Side) :
    readMonomial (i := i) (j := j) (w := w) adjacent side zero = Cochains.zero := rfl

private theorem canonical_model (adjacent : i.val+1 = j.val) (side : Side)
    (knot : IsKnot ⟨n,word i j side w⟩) (q : Int) :
    canonicalClassAbove ⟨n,word i j side w⟩ q ↔
      ∃ v, (sectorGrades i j side w).above q v ∧ (monomialModel i j adjacent side w).d v = Cochains.zero ∧
        atCanonical side v.origin := by
  rw [← canonical_basepoint _ knot (original _) q]
  unfold canonicalAboveAt
  simp only [Above, quantumDegreeAt_original, complexAt_original_d, changeAt_original]
  constructor
  · rintro ⟨v, support, cycle, coeff⟩
    refine ⟨readMonomial adjacent side v, readMonomial_above adjacent side v support, ?_,
      (read_origin adjacent side v).mpr coeff⟩
    rw [monomialModel_read adjacent side, cycle, readMonomial_zero]
  · rintro ⟨v, support, cycle, coeff⟩
    let u := writeMonomial adjacent side v
    have readU : readMonomial adjacent side u = v := read_writeMonomial adjacent side v
    have h := monomialModel_read adjacent side u
    rw [readU, cycle, ← readMonomial_zero adjacent side] at h
    have du : (monomialComplex (word i j side w)).d u = zero := by
      simpa only [write_readMonomial] using congrArg (writeMonomial adjacent side) h.symm
    refine ⟨u, writeMonomial_filtered adjacent side v support, du, (read_origin adjacent side u).mp ?_⟩
    rwa [readU]

private theorem swap_origin (adjacent : i.val+1 = j.val) (v : Coordinates i j .bab w) :
    atCanonical .aba ((swapChart i j adjacent w).map v).origin ↔
      atCanonical .bab v.origin := by
  let m : OrdinaryMatch .aba .none .bab .none := ⟨rfl,rfl,rfl⟩
  have eq := congrFun (tensor_move adjacent m v.origin) (canonicalSector .aba)
  rw [Function.comp_apply, move_canonical adjacent m] at eq
  unfold atCanonical
  exact Iff.of_eq (congrArg (· = true) eq)

private theorem canonical_right (adjacent : i.val+1 = j.val) (q : Int) :
    (∃ v, (sectorGrades i j .bab w).above q v ∧ (monomialModel i j adjacent .bab w).d v = Cochains.zero ∧
      atCanonical .bab v.origin) ↔
    (∃ v, (sectorGrades i j .aba w).flip.above q v ∧ (rightMonomialModel i j adjacent w).d v = Cochains.zero ∧
      atCanonical .aba v.origin) := by
  let e := swapChart i j adjacent w
  constructor
  · rintro ⟨v, support, cycle, coeff⟩
    refine ⟨e.map v, (swap_above adjacent v q).mpr support, ?_, (swap_origin adjacent v).mpr coeff⟩
    change ((monomialModel i j adjacent .bab w).transport e).d (e.map v) = _
    rw [Model.transport_d, cycle, Chart.map_zero]
  · rintro ⟨v, support, cycle, coeff⟩
    have support' : (sectorGrades i j .aba w).flip.above q (e.map (e.reverse.map v)) := by
      rwa [e.map_reverse]
    have coeff' : atCanonical .aba (e.map (e.reverse.map v)).origin := by rwa [e.map_reverse]
    refine ⟨e.reverse.map v, (swap_above adjacent _ q).mp support', ?_, (swap_origin adjacent _).mp coeff'⟩
    have h := (monomialModel i j adjacent .bab w).transport_d e (e.reverse.map v)
    rw [e.map_reverse] at h
    change (rightMonomialModel i j adjacent w).d v = _ at h
    rw [cycle, ← e.map_zero] at h
    simpa only [e.reverse_map] using congrArg e.reverse.map h.symm

/-- The positive adjacent braid relation preserves the canonical
filtration for every knot closure and every threshold. -/
theorem canonical_relation (i j : Fin n) (adjacent : i.val+1 = j.val) (w : BraidWord n)
    (knot : IsKnot ⟨n,word i j .aba w⟩) (q : Int) :
    canonicalClassAbove ⟨n,word i j .aba w⟩ q ↔ canonicalClassAbove ⟨n,word i j .bab w⟩ q := by
  have rightKnot := (knot_relation i j adjacent w).mp knot
  rw [canonical_model adjacent .aba knot q, canonical_model adjacent .bab rightKnot q,
    canonical_right adjacent q]
  exact Model.exists_cycle_flip_iff (monomialModel i j adjacent .aba w)
    (rightMonomialModel i j adjacent w) (sectorGrades i j .aba w) (monomialCore_swap adjacent)
    (monomialModel_square adjacent .aba) (rightMonomialModel_square adjacent)
    (monomialModel_filtered adjacent .aba) (rightMonomialModel_filtered adjacent) q (atCanonical .aba)

/-- The adjacent braid relation preserves knot status in any braid word. -/
theorem knot_relation_in_context (i j : Fin n) (adjacent : i.val+1 = j.val) (front back : BraidWord n) :
    IsKnot ⟨n,front ++ word i j .aba back⟩ ↔ IsKnot ⟨n,front ++ word i j .bab back⟩ := by
  have left := knot_cycle front (word i j .aba back)
  have right := knot_cycle front (word i j .bab back)
  exact left.trans ((knot_relation i j adjacent (back ++ front)).trans right.symm)

/-- The adjacent braid relation preserves the canonical filtration
with an arbitrary prefix and suffix. -/
theorem canonical_relation_in_context (i j : Fin n) (adjacent : i.val+1 = j.val) (front back : BraidWord n)
    (knot : IsKnot ⟨n,front ++ word i j .aba back⟩) (q : Int) :
    canonicalClassAbove ⟨n,front ++ word i j .aba back⟩ q ↔
      canonicalClassAbove ⟨n,front ++ word i j .bab back⟩ q := by
  have left := canonical_cycle front (word i j .aba back) knot q
  have rotatedKnot := (knot_cycle front (word i j .aba back)).mp knot
  have rightKnot := (knot_relation_in_context i j adjacent front back).mp knot
  have right := canonical_cycle front (word i j .bab back) rightKnot q
  exact left.trans ((canonical_relation i j adjacent (back ++ front) rotatedKnot q).trans right.symm)

end Jones.Khovanov.BarNatanReidemeisterThree
