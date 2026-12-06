import Proofs.KhovanovFilteredPage
import Proofs.KhovanovMinimumPivot

/-! Compute page ranks by canceling exactly the minimum pivots whose
filtration increases are smaller than the page index. -/

namespace Jones.Khovanov.Pivot

variable {α : Type}

private def nodesAtGrade (nodes : List α) (grade : α → Int) (q : Int) :
    List {a : α // grade a = q} :=
  nodes.filterMap (fun a => if h : grade a = q then some ⟨a,h⟩ else none)

private theorem nodesAtGrade_map_val (nodes : List α) (grade : α → Int) (q : Int) :
    (nodesAtGrade nodes grade q).map Subtype.val = nodes.filter (fun a => grade a == q) := by
  induction nodes with
  | nil => rfl
  | cons a rest ih =>
    by_cases same : grade a = q <;> simp [nodesAtGrade, same] at ih ⊢ <;> exact ih

theorem pageRank_of_full_basis {grade : α → Int} {d : Complex α} {r : Int}
    (nodes : List α) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    (raises : RaisesFiltration grade r d) (q : Int) :
    HasPageRank d grade r q (nodes.countP fun a => grade a == q) := by
  let slice := nodesAtGrade nodes grade q
  have mapVal : slice.map Subtype.val = nodes.filter (fun a => grade a == q) :=
    nodesAtGrade_map_val nodes grade q
  have sliceNd : slice.Nodup := by
    apply List.Pairwise.of_map (S := fun a b : α => a ≠ b) Subtype.val
      (fun a b ne eq => ne (congrArg Subtype.val eq))
    rw [mapVal]
    exact nd.filter _
  have sliceComplete (s : {a : α // grade a = q}) : s ∈ slice := by
    apply List.mem_filterMap.mpr
    exact ⟨s.val, complete s.val, dite_eq_left s.property⟩
  have size := congrArg List.length mapVal
  rw [List.length_map, ← List.countP_eq_length_filter] at size
  exact size ▸ pageRank_of_raises raises slice sliceNd sliceComplete

/-- The surviving degree table for a page. An increase equal to the
page index is retained because it acts as the page differential. -/
def pageDegreeTable (fuel : Nat) {β : Type} [DecidableEq β]
    (nodes : List β) (d : Complex β) (degree : β → Int × Int) (r : Int) : BigradedBasis :=
  match fuel with
  | 0 => nodes.map degree
  | k+1 =>
    match minimumEntry nodes d (fun a => (degree a).2) with
    | none => nodes.map degree
    | some e =>
      if (degree e.target).2 - (degree e.source).2 < r then
        pageDegreeTable k (e.remaining nodes) e.reduced (fun a => degree a.val) r
      else nodes.map degree
termination_by structural fuel

/-- The quantum multiplicities of the computed table are exactly the
dimensions of the filtered page quotients. -/
theorem pageDegreeTable_rank (fuel : Nat) :
    ∀ {β : Type} [DecidableEq β] (nodes : List β) (_ : nodes.Nodup) (_ : ∀ a, a ∈ nodes)
      (_ : nodes.length ≤ fuel) (d : Complex β) (degree : β → Int × Int) (r q : Int),
      Preserves (fun a => (degree a).2) d → RaisesDegree (fun a => (degree a).1) d →
      HasPageRank d (fun a => (degree a).2) r q ((pageDegreeTable fuel nodes d degree r).countP fun g => g.2 == q) := by
  induction fuel with
  | zero =>
    intro β _ nodes nd complete fits d degree r q keep adjacent
    have empty : nodes = [] := List.length_eq_zero_iff.mp (by omega)
    have raises : RaisesFiltration (fun a => (degree a).2) r d := by
      intro _ _ _ a _
      exact (List.not_mem_nil (empty ▸ complete a)).elim
    simpa [pageDegreeTable, List.countP_map, Function.comp_def] using
      pageRank_of_full_basis nodes nd complete raises q
  | succ k ih =>
    intro β _ nodes nd complete fits d degree r q keep adjacent
    let quantum (a : β) := (degree a).2
    let homological (a : β) := (degree a).1
    cases first : minimumEntry nodes d quantum with
    | none =>
      have allZero := minimumEntry_none nd complete homological adjacent first
      have raises : RaisesFiltration quantum r d := fun {p v} _ a _ => congrFun (allZero v) a
      change HasPageRank d quantum r q ((pageDegreeTable (k+1) nodes d degree r).countP fun g => g.2 == q)
      simp only [pageDegreeTable, show minimumEntry nodes d (fun a => (degree a).2) = none from first]
      simpa [List.countP_map, Function.comp_def, quantum] using pageRank_of_full_basis nodes nd complete raises q
    | some e =>
      let step := quantum e.target - quantum e.source
      have raises : RaisesFiltration quantum step d :=
        differential_raises_from_columns nodes nd complete
          (fun _ _ active => minimumEntry_bound complete first homological adjacent active)
      by_cases early : step < r
      · let rest := e.remaining nodes
        have restNd : rest.Nodup := e.remaining_nodup nodes nd
        have restComplete (a : e.Surviving) : a ∈ rest := (e.mem_remaining nodes a).mpr (complete a.val)
        have size := e.remaining_length nodes nd (complete e.source) (complete e.target)
        change rest.length + 2 = nodes.length at size
        have nonneg : 0 ≤ step := by
          have shift : RaisesFiltration quantum 0 d := fun h => by simpa only [Int.add_zero] using keep h
          exact gap_nonzero shift e.nonzero
        have reducedKeep : Preserves (fun a : e.Surviving => quantum a.val) e.reduced :=
          fun {p v} h => (e.reduced_raises_filtration (Int.le_refl step) raises h).lower (by omega)
        have reducedDegree : RaisesDegree (fun a : e.Surviving => homological a.val) e.reduced :=
          e.reduced_raises_degree (degree_nonzero adjacent e.nonzero) adjacent
        have smaller := ih rest restNd restComplete (by omega) e.reduced (fun a => degree a.val) r q reducedKeep reducedDegree
        have lift := (e.pageRank_cancel_iff (r := r) (q := q) (Int.le_refl step) raises early _).mpr smaller
        simp only [pageDegreeTable, show minimumEntry nodes d (fun a => (degree a).2) = some e from first,
          ite_eq_left (show (degree e.target).2 - (degree e.source).2 < r from early)]
        exact lift
      · have raisesToPage : RaisesFiltration quantum r d :=
          fun {p v} h => (raises h).lower (by omega)
        simp only [pageDegreeTable, show minimumEntry nodes d (fun a => (degree a).2) = some e from first,
          ite_eq_right (show ¬ (degree e.target).2 - (degree e.source).2 < r from early)]
        simpa [List.countP_map, Function.comp_def, quantum] using pageRank_of_full_basis nodes nd complete raisesToPage q

/-- At rank five the two selected pivot increases determine the page
table length at every cutoff. -/
theorem pageDegreeTable_length_of_five [DecidableEq α] {nodes : List α} (nd : nodes.Nodup)
    (complete : ∀ a, a ∈ nodes) (size : nodes.length = 5) {d : Complex α} {degree : α → Int × Int}
    {e : Entry d} {f : Entry e.reduced}
    (first : minimumEntry nodes d (fun a => (degree a).2) = some e)
    (second : minimumEntry (e.remaining nodes) e.reduced (fun a => (degree a.val).2) = some f)
    (cutoff : Int) :
    (pageDegreeTable 5 nodes d degree cutoff).length =
      if (degree e.target).2 - (degree e.source).2 < cutoff then
        if (degree f.target.val).2 - (degree f.source.val).2 < cutoff then 1 else 3
      else 5 := by
  let rest := e.remaining nodes
  let last := f.remaining rest
  have ndRest : rest.Nodup := e.remaining_nodup nodes nd
  have completeRest (a : e.Surviving) : a ∈ rest := (e.mem_remaining nodes a).mpr (complete a.val)
  have sizeRest := e.remaining_length nodes nd (complete e.source) (complete e.target)
  have sizeLast := f.remaining_length rest ndRest (completeRest f.source) (completeRest f.target)
  change rest.length + 2 = nodes.length at sizeRest
  change last.length + 2 = rest.length at sizeLast
  have lastOne : last.length = 1 := by omega
  have restThree : rest.length = 3 := by omega
  have ndLast : last.Nodup := f.remaining_nodup rest ndRest
  have completeLast (a : f.Surviving) : a ∈ last := (f.mem_remaining rest a).mpr (completeRest a.val)
  have absent := minimumEntry_none_of_short last ndLast completeLast (by omega) f.reduced
    (fun a => (degree a.val.val).2)
  change minimumEntry (f.remaining (e.remaining nodes)) f.reduced (fun a => (degree a.val.val).2) = none at absent
  change (e.remaining nodes).length = 3 at restThree
  change (f.remaining (e.remaining nodes)).length = 1 at lastOne
  by_cases a : (degree e.target).2 - (degree e.source).2 < cutoff
  · by_cases b : (degree f.target.val).2 - (degree f.source.val).2 < cutoff
    · simp [pageDegreeTable, first, second, absent, a, b, lastOne]
    · simp [pageDegreeTable, first, second, a, b, restThree]
  · simp [pageDegreeTable, first, a, size]

private theorem canonical_of_singleton [DecidableEq α] {nodes : List α} (nd : nodes.Nodup)
    (complete : ∀ a, a ∈ nodes) (size : nodes.length = 1) {d : Complex α} (degree : α → Int × Int)
    (one : OneCoordinate d) (adjacent : RaisesDegree (fun a => (degree a).1) d)
    (shift : RaisesFiltration (fun a => (degree a).2) 2 d) {x : d.Homology}
    (nonzero : x ≠ d.zeroClass) (degreeZero : d.classInDegree (fun a => (degree a).1) 0 x) :
    ∃ s, nodes.map degree = [(0,s)] ∧ ∀ q, d.classAbove (fun a => (degree a).2) q x ↔ q ≤ s := by
  obtain ⟨s, pairs, table, threshold⟩ := degree_pairing nodes nd complete degree one adjacent shift nonzero degreeZero
  have length := table.length_eq
  rw [List.length_map, size] at length
  cases pairs with
  | nil => exact ⟨s, table.eq_singleton, threshold⟩
  | cons p tail => simp [QuantumPair.degrees] at length

/-- Once a cutoff exceeds all possible degree-one increases, the
page table of a one-coordinate complex records its canonical class. -/
theorem pageDegreeTable_stable (fuel : Nat) :
    ∀ {β : Type} [DecidableEq β] (nodes : List β) (_ : nodes.Nodup) (_ : ∀ a, a ∈ nodes)
      (_ : nodes.length ≤ fuel) (d : Complex β) (degree : β → Int × Int) (cutoff : Int),
      (∀ a z, (degree z).1 = (degree a).1+1 → (degree z).2 - (degree a).2 < cutoff) →
      (one : OneCoordinate d) → RaisesDegree (fun a => (degree a).1) d →
      RaisesFiltration (fun a => (degree a).2) 2 d →
      ∀ x : d.Homology, x ≠ d.zeroClass → d.classInDegree (fun a => (degree a).1) 0 x →
        ∃ s, pageDegreeTable fuel nodes d degree cutoff = [(0,s)] ∧
          ∀ q, d.classAbove (fun a => (degree a).2) q x ↔ q ≤ s := by
  induction fuel with
  | zero =>
    intro β _ nodes nd complete fits d degree cutoff allGaps one adjacent shift x nonzero degreeZero
    have empty : nodes = [] := List.length_eq_zero_iff.mp (by omega)
    have allZero (v : Vector β) : d.d v = zero := funext (fun t => (List.not_mem_nil (empty ▸ complete t)).elim)
    obtain ⟨a, single⟩ := one.singleton_basis nodes nd complete allZero
    rw [single] at fits
    simp at fits
  | succ k ih =>
    intro β _ nodes nd complete fits d degree cutoff allGaps one adjacent shift x nonzero degreeZero
    let quantum (a : β) := (degree a).2
    let homological (a : β) := (degree a).1
    cases first : minimumEntry nodes d quantum with
    | none =>
      have allZero := minimumEntry_none nd complete homological adjacent first
      obtain ⟨a, single⟩ := one.singleton_basis nodes nd complete allZero
      have size : nodes.length = 1 := by rw [single]; rfl
      simp only [pageDegreeTable, show minimumEntry nodes d (fun a => (degree a).2) = none from first]
      exact canonical_of_singleton nd complete size degree one adjacent shift nonzero degreeZero
    | some e =>
      let step := quantum e.target - quantum e.source
      have chainDegree := degree_nonzero adjacent e.nonzero
      have early : step < cutoff := allGaps e.source e.target chainDegree
      have minTwo : 2 ≤ step := gap_nonzero shift e.nonzero
      have minimum : RaisesFiltration quantum step d :=
        differential_raises_from_columns nodes nd complete
          (fun _ _ active => minimumEntry_bound complete first homological adjacent active)
      have restRaises : RaisesFiltration (fun a : e.Surviving => quantum a.val) 2 e.reduced := by
        intro q v above
        exact (e.reduced_raises_filtration (Int.le_refl step) minimum above).lower (by omega)
      let rest := e.remaining nodes
      have restComplete (a : e.Surviving) : a ∈ rest := (e.mem_remaining nodes a).mpr (complete a.val)
      have size := e.remaining_length nodes nd (complete e.source) (complete e.target)
      change rest.length + 2 = nodes.length at size
      have reducedNonzero : e.fromHomology x ≠ e.reduced.zeroClass := by
        intro empty
        have same := congrArg e.onHomology (empty.trans e.fromHomology_zeroClass.symm)
        exact nonzero (by simpa only [e.onHomology_fromHomology] using same)
      obtain ⟨s, table, level⟩ := ih rest (e.remaining_nodup nodes nd) restComplete (by omega)
        e.reduced (fun a => degree a.val) cutoff (fun a z => allGaps a.val z.val)
        (one.cancel e) (e.reduced_raises_degree chainDegree adjacent) restRaises
        (e.fromHomology x) reducedNonzero (e.fromHomology_degree chainDegree adjacent degreeZero)
      refine ⟨s, ?_, fun q => (e.classAbove_cancel_iff (q := q) (Int.le_refl step) minimum x).trans (level q)⟩
      simp only [pageDegreeTable, show minimumEntry nodes d (fun a => (degree a).2) = some e from first,
        ite_eq_left (show (degree e.target).2 - (degree e.source).2 < cutoff from early)]
      exact table

end Jones.Khovanov.Pivot
