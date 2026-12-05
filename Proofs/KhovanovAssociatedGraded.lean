import Proofs.KhovanovGradedHomologyInvariance
import Proofs.KhovanovFilteredPivot
import Proofs.BarNatanFilteredComplex

/-! Passing from a filtered differential to its quantum-degree-preserving part. -/

namespace Jones.Khovanov.Reduction

open Pivot Linearization

private abbrev quantum (c : FiniteComplex) (s : c.Index) : Int := (c.degree s).2

private def slice (c : FiniteComplex) (q : Int) (v : Vector c.Index) : Vector c.Index :=
  fun a => if quantum c a = q then v a else false

private theorem slice_above (c : FiniteComplex) (q : Int) (v : Vector c.Index) :
    Above (quantum c) q (slice c q v) := by
  intro a below
  simp [slice, Int.ne_of_lt below]

private theorem slice_add (c : FiniteComplex) (q : Int) (u v : Vector c.Index) :
    slice c q (add u v) = add (slice c q u) (slice c q v) := by
  funext a
  by_cases same : quantum c a = q <;> simp [slice, add, same]

private theorem differential_slice (c : FiniteComplex) (q : Int) (v : Vector c.Index) :
    slice c q (c.differential.d v) = c.differential.d (slice c q v) := by
  funext t
  have zero_entry (s : c.Index) (different : quantum c s ≠ quantum c t) :
      c.differential.d (basis s) t = false := by
    rw [← c.coefficient_eq]
    exact Bool.eq_false_iff.mpr (fun has => different (congrArg Prod.snd (c.degree_of_nonzero has)).symm)
  by_cases target : quantum c t = q
  · simp only [slice, target, ite_true]
    rw [FiniteComplex.differential_columns c.nodes c.nodup c.complete,
      FiniteComplex.differential_columns c.nodes c.nodup c.complete]
    apply sum_congr
    intro s _
    by_cases source : quantum c s = q
    · simp [slice, source]
    · simp [zero_entry s (target ▸ source)]
  · simp only [slice, target, ite_false]
    rw [FiniteComplex.differential_columns c.nodes c.nodup c.complete, ← sum_false c.nodes]
    apply sum_congr
    intro s _
    by_cases source : quantum c s = q
    · simp [zero_entry s (source ▸ Ne.symm target)]
    · simp [slice, source]

/-- A filtered differential whose slice in each quantum degree is the
differential of the supplied finite bigraded complex. -/
structure FilteredLift (c : FiniteComplex) where
  complex : Complex c.Index
  filtered : Preserves (quantum c) complex
  agrees : ∀ {q v}, Above (quantum c) q v → ∀ t, quantum c t = q →
    complex.d v t = c.differential.d v t

/-- The monomial Bar–Natan differential lifts the ordinary braid cube. -/
def FilteredLift.monomial (b : Braid) : FilteredLift (ofBraid b) where
  complex := BarNatanConjugation.monomialComplex b.word
  filtered := BarNatanConjugation.monomial_filtered
  agrees := BarNatanConjugation.associated_graded_coefficient

variable {c d e : FiniteComplex} {shift shift' : Int}

/-- Additive filtered maps of a specified homological degree. -/
structure FilteredMap (c d : FiniteComplex) (shift : Int := 0) where
  map : Vector c.Index → Vector d.Index
  zeroMap : map zero = zero
  addMap : ∀ u v, map (add u v) = add (map u) (map v)
  filtered : ∀ {q v}, Above (quantum c) q v → Above (quantum d) q (map v)
  homological : ∀ {h v}, supportedIn (fun s => (c.degree s).1) h v →
    supportedIn (fun t => (d.degree t).1) (h + shift) (map v)

private theorem slice_map (f : FilteredMap c d shift) {q : Int} {v : Vector c.Index}
    (above : Above (quantum c) q v) : slice d q (f.map (slice c q v)) = slice d q (f.map v) := by
  have higher : Above (quantum c) (q + 1) (add (slice c q v) v) := by
    intro a below
    by_cases same : quantum c a = q
    · simp [slice, add, same]
    · have low : quantum c a < q := by omega
      simp [slice, add, same, above a low]
  have mapped := f.filtered higher
  rw [f.addMap] at mapped
  funext t
  by_cases same : quantum d t = q
  · simp only [slice, same, ite_true]
    simpa [add] using mapped t (by omega)
  · simp [slice, same]

private def graded (f : FilteredMap c d shift) (v : Vector c.Index) : Vector d.Index :=
  fun t => f.map (slice c (quantum d t) v) t

private theorem slice_graded (f : FilteredMap c d shift) (q : Int) (v : Vector c.Index) :
    slice d q (graded f v) = slice d q (f.map (slice c q v)) := by
  funext t
  by_cases same : quantum d t = q <;> simp [slice, graded, same]

private theorem graded_zero (f : FilteredMap c d shift) : graded f zero = zero := by
  funext t
  have zero_slice : slice c (quantum d t) zero = zero := by
    funext a
    simp [slice, zero]
  exact congrFun (congrArg f.map zero_slice |>.trans f.zeroMap) t

private theorem graded_add (f : FilteredMap c d shift) (u v : Vector c.Index) :
    graded f (add u v) = add (graded f u) (graded f v) := by
  funext t
  simp only [graded, slice_add, f.addMap, add]

private theorem graded_degree (f : FilteredMap c d) {q : Int × Int} {v : Vector c.Index}
    (supported : supportedIn c.degree q v) : supportedIn d.degree q (graded f v) := by
  intro t outside
  by_cases same : quantum d t = q.2
  · have support : supportedIn (fun s => (c.degree s).1) q.1 (slice c (quantum d t) v) := by
      intro a different
      simp [slice, supported a (fun eq => different (congrArg Prod.fst eq))]
    exact f.homological support t (fun eq => outside (Prod.ext (eq.trans (Int.add_zero _)) same))
  · have zero_slice : slice c (quantum d t) v = zero := by
      funext a
      by_cases source : quantum c a = quantum d t
      · simp [slice, source, zero, supported a (fun eq => same (source.symm.trans (congrArg Prod.snd eq)))]
      · simp [slice, source, zero]
    exact congrFun (congrArg f.map zero_slice |>.trans f.zeroMap) t

private theorem slice_eq_of_agrees (lift : FilteredLift c) {q : Int} {v : Vector c.Index}
    (support : Above (quantum c) q v) :
    slice c q (lift.complex.d v) = slice c q (c.differential.d v) := by
  funext t
  by_cases same : quantum c t = q
  · simpa only [slice, same, ite_true] using lift.agrees support t same
  · simp [slice, same]

private theorem slice_filtered_differential (lift : FilteredLift c) (q : Int) (v : Vector c.Index) :
    slice c q (lift.complex.d (slice c q v)) = slice c q (c.differential.d v) := by
  have twice : slice c q (slice c q v) = slice c q v := by
    funext a
    by_cases same : quantum c a = q <;> simp [slice, same]
  rw [slice_eq_of_agrees lift (slice_above c q v), differential_slice, differential_slice, twice]

private theorem graded_chain (lc : FilteredLift c) (ld : FilteredLift d) (f : FilteredMap c d)
    (chain : ∀ v, f.map (lc.complex.d v) = ld.complex.d (f.map v)) (v : Vector c.Index) :
    graded f (c.differential.d v) = d.differential.d (graded f v) := by
  have atSlice (q : Int) :
      slice d q (graded f (c.differential.d v)) =
        slice d q (d.differential.d (graded f v)) := by
    have support := slice_above c q v
    calc
      _ = slice d q (f.map (slice c q (lc.complex.d (slice c q v)))) := by
        rw [slice_graded, slice_filtered_differential]
      _ = slice d q (ld.complex.d (f.map (slice c q v))) := by
        rw [slice_map f (lc.filtered support), chain]
      _ = slice d q (d.differential.d (f.map (slice c q v))) :=
        slice_eq_of_agrees ld (f.filtered support)
      _ = _ := by rw [differential_slice, differential_slice, slice_graded]
  funext t
  simpa [slice] using congrFun (atSlice (quantum d t)) t

private theorem graded_comp_apply (f : FilteredMap c d shift) (g : FilteredMap d e shift')
    (v : Vector c.Index) (t : e.Index) :
    graded g (graded f v) t = g.map (f.map (slice c (quantum e t) v)) t := by
  have same := congrFun (slice_map g (f.filtered (slice_above c (quantum e t) v))) t
  change g.map (slice d (quantum e t) (graded f v)) t = _
  rw [slice_graded]
  simpa [slice] using same

private theorem graded_inverse (f : FilteredMap c d) (g : FilteredMap d c)
    (inverse : ∀ v, g.map (f.map v) = v) (v : Vector c.Index) :
    graded g (graded f v) = v := by
  funext t
  rw [graded_comp_apply, inverse]
  simp [slice]

private theorem graded_homotopy (lift : FilteredLift c) (f : FilteredMap c d) (g : FilteredMap d c)
    (h : FilteredMap c c (-1))
    (identity : ∀ v, add (lift.complex.d (h.map v)) (h.map (lift.complex.d v)) = add (g.map (f.map v)) v)
    (v : Vector c.Index) :
    add (c.differential.d (graded h v)) (graded h (c.differential.d v)) = add (graded g (graded f v)) v := by
  funext t
  let q := quantum c t
  have first : c.differential.d (graded h v) t = lift.complex.d (h.map (slice c q v)) t := by
    have same : slice c q (c.differential.d (graded h v)) =
        slice c q (lift.complex.d (h.map (slice c q v))) := by
      rw [differential_slice, slice_graded, ← differential_slice,
        slice_eq_of_agrees lift (h.filtered (slice_above c q v))]
    simpa [slice, q] using congrFun same t
  have second : graded h (c.differential.d v) t = h.map (lift.complex.d (slice c q v)) t := by
    change h.map (slice c q (c.differential.d v)) t = _
    rw [← slice_filtered_differential lift q v]
    simpa [slice, q] using congrFun (slice_map h (lift.filtered (slice_above c q v))) t
  simp only [add, first, second, graded_comp_apply]
  simpa [add, slice, q] using congrFun (identity (slice c q v)) t

/-- An invertible filtered chain map in both directions induces a graded
ordinary homology equivalence. -/
def GradedHomologyEquivalence.ofFilteredMaps (lc : FilteredLift c) (ld : FilteredLift d)
    (f : FilteredMap c d) (g : FilteredMap d c)
    (fChain : ∀ v, f.map (lc.complex.d v) = ld.complex.d (f.map v))
    (gChain : ∀ v, g.map (ld.complex.d v) = lc.complex.d (g.map v))
    (gf : ∀ v, g.map (f.map v) = v) (fg : ∀ v, f.map (g.map v) = v) :
    GradedHomologyEquivalence c d :=
  .ofChainMaps c d (graded f) (graded g) (graded_zero f) (graded_zero g) (graded_add f) (graded_add g)
    (graded_chain lc ld f fChain) (graded_chain ld lc g gChain)
    (graded_inverse f g gf) (graded_inverse g f fg) (graded_degree f) (graded_degree g)

/-- Inverse filtered chain maps up to filtered homotopy induce a graded
ordinary homology equivalence. -/
def GradedHomologyEquivalence.ofFilteredHomotopy (lc : FilteredLift c) (ld : FilteredLift d)
    (f : FilteredMap c d) (g : FilteredMap d c)
    (fChain : ∀ v, f.map (lc.complex.d v) = ld.complex.d (f.map v))
    (gChain : ∀ v, g.map (ld.complex.d v) = lc.complex.d (g.map v))
    (hc : FilteredMap c c (-1)) (hd : FilteredMap d d (-1))
    (gf : ∀ v, add (lc.complex.d (hc.map v)) (hc.map (lc.complex.d v)) = add (g.map (f.map v)) v)
    (fg : ∀ v, add (ld.complex.d (hd.map v)) (hd.map (ld.complex.d v)) = add (f.map (g.map v)) v) :
    GradedHomologyEquivalence c d :=
  .ofBoundaryWitnesses c d (graded f) (graded g) (graded_zero f) (graded_zero g) (graded_add f) (graded_add g)
    (graded_chain lc ld f fChain) (graded_chain ld lc g gChain)
    (fun u => graded hc u.val) (fun u => graded hd u.val)
    (fun u => by rw [← graded_homotopy lc f g hc gf, u.property, graded_zero, add_zero])
    (fun u => by rw [← graded_homotopy ld g f hd fg, u.property, graded_zero, add_zero])
    (graded_degree f) (graded_degree g)

end Jones.Khovanov.Reduction
