import Proofs.KhovanovMinimumPivot

/-! Record the actual first two minimum pivots in a rank-five filtered complex. -/

namespace Jones.Khovanov.Pivot

variable {α : Type} [DecidableEq α] {d : Complex α}

private theorem choose_pivot (nodes : List α) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    (many : 1 < nodes.length) (h : OneCoordinate d) (grade : α → Int × Int)
    (adjacent : RaisesDegree (fun a => (grade a).1) d) :
    ∃ e : Entry d, minimumEntry nodes d (fun a => (grade a).2) = some e := by
  cases hEntry : minimumEntry nodes d (fun a => (grade a).2) with
  | none =>
    have zero := minimumEntry_none nd complete _ adjacent hEntry
    obtain ⟨_,one⟩ := h.singleton_basis nodes nd complete zero
    simp [one] at many
  | some e => exact ⟨e, rfl⟩

/-- After canceling the selected entry, no smaller quantum increase can appear. -/
theorem selected_reduced_raises {nodes : List α} (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    {grade : α → Int × Int} (adjacent : RaisesDegree (fun a => (grade a).1) d) {e : Entry d}
    (found : minimumEntry nodes d (fun a => (grade a).2) = some e) :
    RaisesFiltration (fun a : e.Surviving => (grade a.val).2) ((grade e.target).2 - (grade e.source).2) e.reduced :=
  e.reduced_raises_filtration (Int.le_refl _)
    (differential_raises_from_columns nodes nd complete (fun _ _ => minimumEntry_bound complete found _ adjacent))

private theorem next_shift {nodes : List α} (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    {grade : α → Int × Int} (adjacent : RaisesDegree (fun a => (grade a).1) d)
    (shift : RaisesFiltration (fun a => (grade a).2) 2 d) {e : Entry d}
    (found : minimumEntry nodes d (fun a => (grade a).2) = some e) :
    RaisesFiltration (fun a : e.Surviving => (grade a.val).2) 2 e.reduced := by
  have increase := gap_nonzero shift e.nonzero
  intro q v above a below
  exact selected_reduced_raises nd complete adjacent found above a (by
    change (grade a.val).2 < q + 2 at below
    change (grade a.val).2 < q + ((grade e.target).2 - (grade e.source).2)
    omega)

private theorem lower_nonzero (e : Entry d) {x : d.Homology} (h : x ≠ d.zeroClass) :
    e.fromHomology x ≠ e.reduced.zeroClass := by
  intro eq
  apply h
  have changeClass := congrArg e.onHomology (eq.trans e.fromHomology_zeroClass.symm)
  rwa [e.onHomology_fromHomology, e.onHomology_fromHomology] at changeClass

private theorem minimum_above_iff {nodes : List α} (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    {grade : α → Int × Int} (adjacent : RaisesDegree (fun a => (grade a).1) d)
    {e : Entry d} (found : minimumEntry nodes d (fun a => (grade a).2) = some e)
    (x : d.Homology) (q : Int) :
    d.classAbove (fun a => (grade a).2) q x ↔
      e.reduced.classAbove (fun a => (grade a.val).2) q (e.fromHomology x) :=
  e.classAbove_cancel_iff (Int.le_refl _)
    (differential_raises_from_columns nodes nd complete (fun _ _ => minimumEntry_bound complete found _ adjacent)) x

private theorem remaining_grades (e : Entry d) (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ a, a ∈ nodes) (grade : α → Int × Int) :
    (nodes.map grade).Perm (grade e.source :: grade e.target ::
      (e.remaining nodes).map (fun a => grade a.val)) := by
  simpa only [List.map_cons, List.map_map, Function.comp_def] using
    (e.remaining_perm nodes nd (complete e.source) (complete e.target)).map grade

private theorem length_pairs (ps : List QuantumPair) : (ps.flatMap QuantumPair.degrees).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.flatMap_cons, QuantumPair.degrees, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- At rank five the first two selected entries account for all four canceled
indices. The remaining degree still records the canonical threshold. -/
theorem rank_five_selected_pivots (nodes : List α) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    (rank : nodes.length = 5) (grade : α → Int × Int) (h : OneCoordinate d)
    (adjacent : RaisesDegree (fun a => (grade a).1) d)
    (shift : RaisesFiltration (fun a => (grade a).2) 2 d)
    {x : d.Homology} (nonzero : x ≠ d.zeroClass) (degree : d.classInDegree (fun a => (grade a).1) 0 x) :
    ∃ (e : Entry d) (f : Entry e.reduced) (q : Int),
      minimumEntry nodes d (fun a => (grade a).2) = some e ∧
      minimumEntry (e.remaining nodes) e.reduced (fun a => (grade a.val).2) = some f ∧
      (nodes.map grade).Perm [(0,q), grade e.source, grade e.target, grade f.source.val, grade f.target.val] ∧
      ∀ r, d.classAbove (fun a => (grade a).2) r x ↔ r ≤ q := by
  obtain ⟨e, first⟩ := choose_pivot nodes nd complete (by omega) h grade adjacent
  let ns := e.remaining nodes
  let grade₁ (z : e.Surviving) := grade z.val
  have nd₁ := e.remaining_nodup nodes nd
  have complete₁ (z : e.Surviving) : z ∈ ns := (e.mem_remaining nodes z).mpr (complete z.val)
  have len := e.remaining_length nodes nd (complete e.source) (complete e.target)
  have rank₁ : ns.length = 3 := by
    change (e.remaining nodes).length = 3
    omega
  have firstDegree := degree_nonzero adjacent e.nonzero
  have adjacent₁ : RaisesDegree (fun a => (grade₁ a).1) e.reduced :=
    e.reduced_raises_degree firstDegree adjacent
  have shift₁ : RaisesFiltration (fun a => (grade₁ a).2) 2 e.reduced :=
    next_shift nd complete adjacent shift first
  obtain ⟨f, second⟩ := choose_pivot ns nd₁ complete₁ (by omega) (h.cancel e) grade₁ adjacent₁
  let ms := f.remaining ns
  let grade₂ (z : f.Surviving) := grade₁ z.val
  have nd₂ := f.remaining_nodup ns nd₁
  have complete₂ (z : f.Surviving) : z ∈ ms := (f.mem_remaining ns z).mpr (complete₁ z.val)
  have len₂ := f.remaining_length ns nd₁ (complete₁ f.source) (complete₁ f.target)
  have rank₂ : ms.length = 1 := by
    change (f.remaining ns).length = 1
    omega
  have secondDegree := degree_nonzero adjacent₁ f.nonzero
  obtain ⟨q,ps,remaining,threshold⟩ := degree_pairing ms nd₂ complete₂ grade₂ ((h.cancel e).cancel f)
    (f.reduced_raises_degree secondDegree adjacent₁) (next_shift nd₁ complete₁ adjacent₁ shift₁ second)
    (lower_nonzero f (lower_nonzero e nonzero)) (f.fromHomology_degree secondDegree adjacent₁
      (e.fromHomology_degree firstDegree adjacent degree))
  have noPairs := remaining.length_eq
  rw [List.length_map, rank₂, List.length_cons, length_pairs] at noPairs
  have empty : ps = [] := List.length_eq_zero_iff.mp (by omega)
  subst ps
  have pair₁ := remaining_grades e nodes nd complete grade
  have pair₂ := remaining_grades f ns nd₁ complete₁ grade₁
  have perm := pair₁.trans (List.Perm.cons _ (List.Perm.cons _ (pair₂.trans
    (List.Perm.cons _ (List.Perm.cons _ remaining)))))
  have rotate := List.perm_append_comm (l₁ := [grade e.source, grade e.target, grade f.source.val, grade f.target.val])
    (l₂ := [(0,q)])
  refine ⟨e,f,q,first,second, ?_, ?_⟩
  · exact perm.trans rotate
  · intro r
    exact (minimum_above_iff nd complete adjacent first x r).trans
      ((minimum_above_iff nd₁ complete₁ adjacent₁ second (e.fromHomology x) r).trans (threshold r))

/-- The determinant of the indicated two-by-two differential submatrix over F₂. -/
def differentialMinor (d : Complex α) (source₁ source₂ target₁ target₂ : α) : Bool :=
  ((d.d (basis source₁) target₁ && d.d (basis source₂) target₂) ^^
    (d.d (basis source₂) target₁ && d.d (basis source₁) target₂))

/-- A second pivot gives a nonzero minor of the original differential. -/
theorem Entry.pivot_minor (e : Entry d) (f : Entry e.reduced) :
    differentialMinor d e.source f.source.val e.target f.target.val = true := by
  have basisExtend : e.extend (basis f.source) = basis f.source.val := by
    funext t
    by_cases keep : t ≠ e.source ∧ t ≠ e.target
    · simp [Entry.extend, basis, keep, Subtype.ext_iff]
    · have ne : f.source.val ≠ t := fun eq => keep (eq ▸ f.source.property)
      simp [Entry.extend, basis, keep, ne]
  have entry := f.nonzero
  rw [e.reduced_apply, basisExtend] at entry
  simpa [differentialMinor, e.nonzero, Entry.restrict, add, scale] using entry

end Jones.Khovanov.Pivot
