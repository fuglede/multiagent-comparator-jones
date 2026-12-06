import Proofs.KhovanovRationalLeadingPivot

/-! Filtration support of the homology after setting H to one. Each
pivot pair is contractible in this specialization, and the inclusion
and retraction preserve the filtration. -/

namespace Jones.Khovanov.RationalHomology

namespace Complex

/-- Some nonzero homology class admits a cycle at or above the specified weight. -/
def HasNonzeroClassAbove (C : Complex) (weight : C.Index → Int) (p : Int) : Prop :=
  ∃ z : C.Cycle, (∀ t, weight t < p → C.coeff z.val t = 0) ∧ C.classOf z ≠ C.zeroClass

end Complex

namespace ChainMap

variable {A B : Complex} {s : A.Index → Int} {t : B.Index → Int} {p : Int}

/-- A filtration-preserving chain map injective on homology carries
nonzero classes at the given level to nonzero classes at that level. -/
theorem hasNonzeroClassAbove (f : ChainMap A B)
    (preserves : ∀ v, (∀ i, s i < p → A.coeff v i = 0) → ∀ j, t j < p → B.coeff (f v) j = 0)
    (injective : Function.Injective f.homology) :
    A.HasNonzeroClassAbove s p → B.HasNonzeroClassAbove t p := by
  rintro ⟨z, support, nonzero⟩
  refine ⟨f.cycle z, preserves z.val support, fun eq => nonzero (injective ?_)⟩
  rw [f.homology_classOf, eq, f.homology_zero]

end ChainMap

end Jones.Khovanov.RationalHomology

namespace Jones.Khovanov.RationalFiltration

open RationalHomology (Complex ChainMap)
open RationalBarNatan (ofLinear)

variable {α β : Type}

namespace Linear

/-- Regard a linear chain map as a map of rational complexes. -/
def chainMap {d : Linear α} {e : Linear β}
    {ds : ∀ v, d (d v) = zero} {es : ∀ v, e (e v) = zero} (f : Linear α β)
    (commutes : ∀ v, f (d v) = e (f v)) : ChainMap (ofLinear d ds) (ofLinear e es) where
  map := f
  map_combine u a v := by
    change Cochain α at u v
    change f (sub u (scale a v)) = sub (f u) (scale a (f v))
    rw [f.map_sub, f.map_scale]
  commute := commutes

theorem hasNonzeroClassAbove_of_zero [DecidableEq α] (d : Linear α) (square : ∀ v, d (d v) = zero)
    (vanishes : ∀ v, d v = zero) (weight : α → Int) (p : Int) :
    (ofLinear d square).HasNonzeroClassAbove weight p ↔ ∃ s, p ≤ weight s := by
  let C := ofLinear d square
  constructor
  · rintro ⟨v,support,nonzero⟩
    apply Classical.byContradiction
    intro noHigh
    have eq : v.val = C.zero := by
      funext t
      exact support t (Int.lt_of_not_ge (fun h => noHigh ⟨t,h⟩))
    exact nonzero ((C.classOf_eq_zero_iff v).mpr ⟨C.zero, C.d_zero.trans eq.symm⟩)
  · rintro ⟨s,high⟩
    let v : C.Cycle := ⟨basisVector s, vanishes (basisVector s)⟩
    refine ⟨v, ?_, ?_⟩
    · intro t below
      exact ite_eq_right (fun same => by subst t; omega)
    · intro trivial
      obtain ⟨w, hw⟩ := (C.classOf_eq_zero_iff v).mp trivial
      change Cochain α at w
      change d w = basisVector s at hw
      rw [vanishes] at hw
      have atS := congrFun hw s
      simp [basisVector, zero] at atS

end Linear

namespace Pivot

variable [DecidableEq α] {d : Linear α} (e : Pivot d) (square : ∀ v, d (d v) = zero)

def underlyingInclusion : ChainMap (ofLinear e.reduced (e.reduced_square square)) (ofLinear d square) :=
  Linear.chainMap (ds := e.reduced_square square) (es := square) e.inclusion (e.inclusion_chain square)

def underlyingRetraction : ChainMap (ofLinear d square) (ofLinear e.reduced (e.reduced_square square)) :=
  Linear.chainMap (ds := square) (es := e.reduced_square square) e.retraction (e.retraction_chain square)

theorem underlyingRetract_include_homology (h : (ofLinear e.reduced (e.reduced_square square)).Homology) :
    (e.underlyingRetraction square).homology ((e.underlyingInclusion square).homology h) = h :=
  ChainMap.homology_comp_cancel _ _ (fun v => e.retraction_inclusion square v) h

theorem underlyingInclude_retract_homology (h : (ofLinear d square).Homology) :
    (e.underlyingInclusion square).homology ((e.underlyingRetraction square).homology h) = h := by
  let A := ofLinear d square
  refine ChainMap.homology_comp_of_homotopy (e.underlyingInclusion square) (e.underlyingRetraction square)
    e.homotopy e.homotopy.map_zero ?_ h
  intro v
  change Cochain α at v
  change e.inclusion (e.retraction v) = A.sub (A.sub v (d (e.homotopy v))) (e.homotopy (d v))
  rw [e.inclusion_retraction square, e.project_def]
  funext t
  change (v t - d (e.homotopy v) t) - e.homotopy (d v) t =
    (v t - 1 * d (e.homotopy v) t) - 1 * e.homotopy (d v) t
  simp [Rat.one_mul]

/-- At H = 1 the surviving complex has the same filtration support on
homology, even when the pivot homotopy itself lowers weight. -/
theorem underlyingAbove_iff {weight : α → Int}
    (least : RaisesBy weight weight (weight e.target - weight e.source) d) (p : Int) :
    (ofLinear d square).HasNonzeroClassAbove weight p ↔
      (ofLinear e.reduced (e.reduced_square square)).HasNonzeroClassAbove (weight ∘ Subtype.val) p := by
  constructor
  · apply (e.underlyingRetraction square).hasNonzeroClassAbove
    · intro v support t ht
      change weight t.val < p at ht
      exact e.retraction_preserves least p v support t (by change weight t.val < p + 0; omega)
    · intro u v same
      exact (e.underlyingInclude_retract_homology square u).symm.trans
        ((congrArg (e.underlyingInclusion square).homology same).trans (e.underlyingInclude_retract_homology square v))
  · apply (e.underlyingInclusion square).hasNonzeroClassAbove
    · intro v support t ht
      exact e.inclusion_preserves least p v support t (by simpa only [Int.add_zero] using ht)
    · intro u v same
      exact (e.underlyingRetract_include_homology square u).symm.trans
        ((congrArg (e.underlyingRetraction square).homology same).trans (e.underlyingRetract_include_homology square v))

end Pivot

end Jones.Khovanov.RationalFiltration
