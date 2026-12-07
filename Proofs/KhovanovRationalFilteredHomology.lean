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

/-- Every cycle in the upper filtration cut bounds inside that cut. -/
def AcyclicAbove (weight : α → Int) (d : Linear α) (cutoff : Int) : Prop :=
  ∀ z, Filtered weight cutoff z → d z = zero → ∃ w, Filtered weight cutoff w ∧ d w = z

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

include square in
/-- A pivot whose two generators lie on the same side of a cut
preserves acyclicity of the upper subcomplex. -/
theorem acyclicAbove_of_reduced {weight : α → Int} {cutoff : Int}
    (least : RaisesBy weight weight (weight e.target - weight e.source) d)
    (sameSide : weight e.source < cutoff → weight e.target < cutoff)
    (acyclic : AcyclicAbove (weight ∘ Subtype.val) e.reduced cutoff) :
    AcyclicAbove weight d cutoff := by
  intro z high closed
  have retractHigh : Filtered (weight ∘ Subtype.val) cutoff (e.retraction z) := by
    intro t ht
    exact e.retraction_preserves least cutoff z high t (by simpa only [Int.add_zero] using ht)
  have retractClosed : e.reduced (e.retraction z) = zero := by
    rw [← e.retraction_chain square, closed, e.retraction.map_zero]
  obtain ⟨v,vHigh,bounds⟩ := acyclic (e.retraction z) retractHigh retractClosed
  have includeHigh : Filtered weight cutoff (e.inclusion v) := by
    intro t ht
    exact e.inclusion_preserves least cutoff v vHigh t (by simpa only [Int.add_zero] using ht)
  have homotopyHigh : Filtered weight cutoff (e.homotopy z) := by
    intro t ht
    change (z e.target / e.entry) * basisVector e.source t = 0
    by_cases same : t = e.source
    · subst t
      rw [high e.target (sameSide ht), Rat.div_def, Rat.zero_mul, Rat.zero_mul]
    · simp [basisVector, same, Rat.mul_zero]
  refine ⟨add (e.inclusion v) (e.homotopy z), ?_, ?_⟩
  · intro t ht
    change e.inclusion v t + e.homotopy z t = 0
    rw [includeHigh t ht, homotopyHigh t ht, Rat.zero_add]
  · rw [d.map_add, ← e.inclusion_chain square, bounds, e.inclusion_retraction square,
      e.project_def, closed, e.homotopy.map_zero]
    funext t
    change ((z t - d (e.homotopy z) t) - 0) + d (e.homotopy z) t = z t
    rw [Rat.sub_eq_add_neg (_ - _) 0, Rat.neg_zero, Rat.add_zero, Rat.sub_add_cancel]

include square in
theorem acyclicAbove_reduced {weight : α → Int} {cutoff : Int}
    (least : RaisesBy weight weight (weight e.target - weight e.source) d)
    (acyclic : AcyclicAbove weight d cutoff) :
    AcyclicAbove (weight ∘ Subtype.val) e.reduced cutoff := by
  intro z high closed
  have included : Filtered weight cutoff (e.inclusion z) := by
    intro t ht
    exact e.inclusion_preserves least cutoff z high t (by simpa only [Int.add_zero] using ht)
  have cycle : d (e.inclusion z) = zero := by
    rw [← e.inclusion_chain square, closed, e.inclusion.map_zero]
  obtain ⟨v,vHigh,bounds⟩ := acyclic (e.inclusion z) included cycle
  refine ⟨e.retraction v, ?_, ?_⟩
  · intro t ht
    exact e.retraction_preserves least cutoff v vHigh t (by simpa only [Int.add_zero] using ht)
  · rw [← e.retraction_chain square, bounds, e.retraction_inclusion square]

include square in
theorem acyclicAbove_no_crossing {weight : α → Int} {cutoff : Int}
    (least : RaisesBy weight weight (weight e.target - weight e.source) d)
    (acyclic : AcyclicAbove weight d cutoff) (sourceBelow : weight e.source < cutoff) :
    weight e.target < cutoff := by
  apply Int.lt_of_not_ge
  intro targetAbove
  have input : Filtered weight (weight e.source) (basisVector e.source) := by
    intro t ht
    exact ite_eq_right (fun same => by subst t; omega)
  have output : Filtered weight cutoff (d (basisVector e.source)) := by
    intro t ht
    exact least (weight e.source) _ input t (by omega)
  obtain ⟨v,vHigh,preimage⟩ := acyclic _ output (square _)
  have missing : d v e.target = 0 := least cutoff v vHigh e.target (by omega)
  exact e.nonzero ((congrFun preimage e.target).symm.trans missing)

end Pivot

end Jones.Khovanov.RationalFiltration
