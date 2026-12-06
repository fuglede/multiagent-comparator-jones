import Proofs.KhovanovRationalFilteredEvaluation
import Proofs.KhovanovRationalMirrorPairing
import Proofs.BarNatanMirrorFiltration

/-! The rational Bar–Natan filtration level changes sign under the
explicit braid mirror. -/

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube
open MirrorCube
open RationalFiltration (scale sub zero)

private theorem pair_cycles_eq_canonical (b : Braid) (knot : IsKnot b)
    (x : (specializedComplex b.word).Cycle) (y : (specializedComplex (mirrorWord b.word)).Cycle) :
    rationalMirrorPair x.val y.val =
      canonicalCoordinateRat b.word x.val *
        (canonicalCoordinateRat (mirrorWord b.word) y.val *
          rationalMirrorPair (canonicalCycle b.word).val (canonicalCycle (mirrorWord b.word)).val) := by
  let c : State b.word → Rat := (canonicalCycle b.word).val
  let c' : State (mirrorWord b.word) → Rat := (canonicalCycle (mirrorWord b.word)).val
  let xVal : State b.word → Rat := x.val
  let yVal : State (mirrorWord b.word) → Rat := y.val
  let a := canonicalCoordinateRat b.word xVal
  let a' := canonicalCoordinateRat (mirrorWord b.word) yVal
  have yClosed : specializedDifferential (mirrorWord b.word) yVal = zero := y.property
  have cClosed : specializedDifferential b.word c = zero := (canonicalCycle b.word).property
  obtain ⟨v,hv⟩ := canonicalCycle_boundary_difference b knot x
  change specializedDifferential b.word v = sub xVal (scale a c) at hv
  have left : rationalMirrorPair xVal yVal = a * rationalMirrorPair c yVal := by
    have pairing := rationalMirrorPair_differential v yVal
    rw [hv,yClosed,rationalMirrorPair_zero_right,rationalMirrorPair_sub_left,
      rationalMirrorPair_scale_left] at pairing
    simpa only [Rat.sub_add_cancel, Rat.zero_add] using
      congrArg (· + a * rationalMirrorPair c yVal) pairing
  have knot' := (mirror_knot b).mpr knot
  obtain ⟨v',hv'⟩ := canonicalCycle_boundary_difference (mirror b) knot' y
  change State (mirrorWord b.word) → Rat at v'
  change specializedDifferential (mirrorWord b.word) v' = sub yVal (scale a' c') at hv'
  have right : rationalMirrorPair c yVal = a' * rationalMirrorPair c c' := by
    have pairing := (rationalMirrorPair_differential c v').symm
    rw [hv',cClosed,rationalMirrorPair_zero_left,rationalMirrorPair_sub_right,
      rationalMirrorPair_scale_right] at pairing
    simpa only [Rat.sub_add_cancel, Rat.zero_add] using
      congrArg (· + a' * rationalMirrorPair c c') pairing
  exact left.trans (congrArg (a * ·) right)

private theorem reflected_evaluation (b : Braid) (knot : IsKnot b) :
    ∃ (x : (specializedComplex b.word).Cycle) (y : (specializedComplex (mirrorWord b.word)).Cycle),
      (∀ t, t.bidegree.2 < -rationalCanonicalLevel b knot → y.val t = 0) ∧
      rationalMirrorPair x.val y.val ≠ 0 := by
  obtain ⟨a,kills,support,x,detects⟩ := exists_rationalCanonical_evaluation b knot
  let y := rationalTraceDual a
  have closed : specializedDifferential (mirrorWord b.word) y = zero := by
    apply rationalMirrorPair_nondegenerate_right
    intro v
    exact (rationalMirrorPair_differential v y).symm.trans
      ((rationalMirrorPair_traceDual (specializedDifferential b.word v) a).trans (kills v))
  refine ⟨x, ⟨y,closed⟩, rationalTraceDual_filtration support, ?_⟩
  exact fun eq => detects ((rationalMirrorPair_traceDual (w := b.word) x.val a).symm.trans eq)

/-- At H = 1 the rational reduced Bar–Natan level of the sign-reversed
braid is the negative of the original level. -/
theorem rationalCanonicalLevel_mirror (b : Braid) (knot : IsKnot b) :
    rationalCanonicalLevel (mirror b) ((mirror_knot b).mpr knot) = -rationalCanonicalLevel b knot := by
  let knot' := (mirror_knot b).mpr knot
  let q := rationalCanonicalLevel b knot
  let r := rationalCanonicalLevel (mirror b) knot'
  obtain ⟨x,y,support,detects⟩ := reflected_evaluation b knot
  have xClosed : specializedDifferential b.word x.val = zero := x.property
  have yNonzero : (specializedComplex (mirrorWord b.word)).classOf y ≠
      (specializedComplex (mirrorWord b.word)).zeroClass := by
    intro vanishes
    obtain ⟨v,hv⟩ := ((specializedComplex (mirrorWord b.word)).classOf_eq_zero_iff y).mp vanishes
    change State (mirrorWord b.word) → Rat at v
    change specializedDifferential (mirrorWord b.word) v = y.val at hv
    let xVal : State b.word → Rat := x.val
    have eq := rationalMirrorPair_differential xVal v
    have xIsClosed : specializedDifferential b.word xVal = zero := xClosed
    rw [xIsClosed,rationalMirrorPair_zero_left,hv] at eq
    exact detects eq.symm
  have lower : -q ≤ r := (rationalCanonicalClassAbove_iff (mirror b) knot' (-q)).mp ⟨y,support,yNonzero⟩
  have pairCanonical :
      rationalMirrorPair (canonicalCycle b.word).val (canonicalCycle (mirrorWord b.word)).val ≠ 0 := by
    intro zero
    apply detects
    rw [pair_cycles_eq_canonical b knot x y,zero,Rat.mul_zero,Rat.mul_zero]
  obtain ⟨v,highV,vNonzero⟩ := (rationalCanonicalClassAbove_iff b knot q).mpr (Int.le_refl q)
  obtain ⟨z,highZ,zNonzero⟩ := (rationalCanonicalClassAbove_iff (mirror b) knot' r).mpr (Int.le_refl r)
  have vCoord := canonicalCoordinateRat_nonzero b knot v vNonzero
  have zCoord := canonicalCoordinateRat_nonzero (mirror b) knot' z zNonzero
  have upper : r ≤ -q := by
    apply Int.le_of_not_gt
    intro high
    have eq : rationalMirrorPair (w := b.word) v.val z.val = 0 :=
      rationalMirrorPair_above highV highZ (by omega)
    rw [pair_cycles_eq_canonical b knot v z] at eq
    exact pairCanonical ((Rat.mul_eq_zero.mp ((Rat.mul_eq_zero.mp eq).resolve_left vCoord)).resolve_left zCoord)
  exact Int.le_antisymm upper lower

/-- Agreement of the two scalar filtration levels is invariant under
mirroring. -/
theorem rational_modTwo_agreement_mirror (b : Braid) (knot : IsKnot b) :
    (∀ p, Reduction.canonicalClassAbove (mirror b) p ↔ rationalCanonicalClassAbove (mirror b) p) ↔
      (∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p) := by
  obtain ⟨r,original,opposite⟩ := canonical_mirror_filtration b knot
  let a := rationalCanonicalLevel b knot
  have matchL : (∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p) ↔ a = r := by
    constructor
    · intro same
      apply rationalCanonicalLevel_eq_of_threshold b knot r
      exact fun p => (same p).symm.trans (original p)
    · intro eq p
      rw [original, rationalCanonicalClassAbove_iff b knot, show rationalCanonicalLevel b knot = r from eq]
  have matchR : (∀ p, Reduction.canonicalClassAbove (mirror b) p ↔ rationalCanonicalClassAbove (mirror b) p) ↔ -a = -r := by
    constructor
    · intro same
      have level := rationalCanonicalLevel_eq_of_threshold (mirror b) ((mirror_knot b).mpr knot) (-r)
        (fun p => (same p).symm.trans (opposite p))
      exact (rationalCanonicalLevel_mirror b knot).symm.trans level
    · intro eq p
      rw [opposite, rationalCanonicalClassAbove_iff (mirror b) ((mirror_knot b).mpr knot),
        rationalCanonicalLevel_mirror b knot, show -rationalCanonicalLevel b knot = -r from eq]
  rw [matchL,matchR]
  omega

end Jones.Khovanov.RationalBarNatan
