import Proofs.BarNatanReducedModel
import Proofs.BarNatanDegreePairing
import Proofs.KhovanovLeadingPivot
import Proofs.KhovanovPageNormalForm
import Proofs.KhovanovPageTransition

/-! Compute the quantum dimensions of the concrete reduced Bar–Natan
pages from the transferred ordinary homology basis. -/

namespace Jones.Khovanov.Reduction

open Pivot BarNatanConjugation

/-- Compute the surviving degrees at a positive quantum cutoff,
starting with the ordinary homology table. -/
def barNatanPageDegreeTable (b : Braid) (cutoff : Int) : BigradedBasis :=
  let c := (braidNormalForm b).terminal
  if cutoff ≤ 2 then c.degreeTable
  else
    let m := braidFilteredModel b
    cachedPageDegreeTable c.nodes.length c.nodes c.complete m.transferred (m.cachedColumns ()) c.degree cutoff

theorem barNatanPageDegreeTable_eq (b : Braid) (cutoff : Int) :
    barNatanPageDegreeTable b cutoff =
      let c := (braidNormalForm b).terminal
      if cutoff ≤ 2 then c.degreeTable else
        pageDegreeTable c.nodes.length c.nodes (braidFilteredModel b).transferred c.degree cutoff := by
  simp only [barNatanPageDegreeTable, cachedPageDegreeTable_eq]

/-- Each quantum multiplicity of the computed table is the dimension
of the corresponding concrete reduced Bar–Natan page quotient. -/
theorem barNatanPageDegreeTable_rank (b : Braid) (cutoff q : Int) (positive : 0 < cutoff) :
    HasPageRank (monomialComplex b.word) (fun s => s.bidegree.2) cutoff q
      ((barNatanPageDegreeTable b cutoff).countP fun g => g.2 == q) := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  apply (m.pageRank_iff positive).mpr
  rw [barNatanPageDegreeTable_eq]
  change HasPageRank m.transferred (fun a : c.Index => (c.degree a).2) cutoff q
    ((if cutoff ≤ 2 then c.degreeTable else
      pageDegreeTable c.nodes.length c.nodes m.transferred c.degree cutoff).countP fun g => g.2 == q)
  by_cases first : cutoff ≤ 2
  · rw [ite_eq_left first]
    have bound : RaisesFiltration (fun a : c.Index => (c.degree a).2) cutoff m.transferred :=
      fun {p v} above => (m.raises above).lower (by omega)
    simpa [FiniteComplex.degreeTable, List.countP_map, Function.comp_def] using
      pageRank_of_full_basis c.nodes c.nodup c.complete bound q
  · rw [ite_eq_right first]
    have preserves : Preserves (fun a : c.Index => (c.degree a).2) m.transferred :=
      fun {p v} h => (m.raises h).lower (by omega)
    exact pageDegreeTable_rank c.nodes.length c.nodes c.nodup c.complete
      (Nat.le_refl _) m.transferred c.degree cutoff q preserves m.homologicalShift

theorem barNatanPageDegreeTable_rank_iff (b : Braid) (cutoff q : Int) (positive : 0 < cutoff) (n : Nat) :
    HasPageRank (monomialComplex b.word) (fun s => s.bidegree.2) cutoff q n ↔
      n = (barNatanPageDegreeTable b cutoff).countP (fun g => g.2 == q) := by
  have computed := barNatanPageDegreeTable_rank b cutoff q positive
  constructor
  · intro given
    obtain ⟨_, ⟨injGiven, ontoGiven⟩, _⟩ := given
    obtain ⟨_, ⟨injComputed, ontoComputed⟩, _⟩ := computed
    exact binary_dimension_unique injGiven ontoGiven injComputed ontoComputed
  · intro same
    exact same ▸ computed

/-- A change in the total table length across two successive
cutoffs certifies a nonzero page differential. -/
theorem exists_nonzero_page_differential_of_length_change (b : Braid) (r : Int) (positive : 0 < r)
    (different : (barNatanPageDegreeTable b r).length ≠ (barNatanPageDegreeTable b (r+1)).length) :
    let c := monomialComplex b.word
    let quantum (s : ConcreteCube.State b.word) := s.bidegree.2
    ∃ (q : Int) (x : FilteredPage c quantum r q), x.differential ≠ FilteredPage.zero c quantum r (q+r) := by
  let c := monomialComplex b.word
  let quantum (s : ConcreteCube.State b.word) := s.bidegree.2
  change ∃ (q : Int) (x : FilteredPage c quantum r q), x.differential ≠ FilteredPage.zero c quantum r (q+r)
  apply Classical.byContradiction
  intro absent
  have zeroAt (q : Int) (x : FilteredPage c quantum r q) :
      x.differential = FilteredPage.zero c quantum r (q+r) :=
    Classical.byContradiction (fun active => absent ⟨q,x,active⟩)
  have dimensions (q : Int) := (barNatanPageDegreeTable_rank_iff b (r+1) q (by omega) _).mp
    (FilteredPage.hasPageRank_succ_of_zero (zeroAt (q-r)) (zeroAt q) (barNatanPageDegreeTable_rank b r q positive))
  have perm : ((barNatanPageDegreeTable b r).map Prod.snd).Perm ((barNatanPageDegreeTable b (r+1)).map Prod.snd) := by
    apply List.perm_iff_count.mpr
    intro q
    simpa only [List.count_eq_countP, List.countP_map, Function.comp_def] using dimensions q
  exact different (by simpa only [List.length_map] using perm.length_eq)

/-- A nonzero class of a page must occur in a quantum degree listed
in its computed table. -/
theorem quantum_mem_of_nonzero_pageClass (b : Braid) (r q : Int) (positive : 0 < r)
    (x : FilteredPage (monomialComplex b.word) (fun s => s.bidegree.2) r q)
    (active : x ≠ FilteredPage.zero (monomialComplex b.word) (fun s => s.bidegree.2) r q) :
    q ∈ (barNatanPageDegreeTable b r).map Prod.snd := by
  apply Classical.byContradiction
  intro absent
  have countZero := List.count_eq_zero.mpr absent
  rw [List.count_eq_countP, List.countP_map, Function.comp_def] at countZero
  have dimension := barNatanPageDegreeTable_rank b r q positive
  rw [countZero] at dimension
  obtain ⟨read, ⟨injective, _⟩, _⟩ := dimension
  exact active (injective (funext (fun i => Fin.elim0 i)))

theorem page_differential_zero_of_table_length_le_one (b : Braid) (r : Int) (positive : 0 < r)
    (small : (barNatanPageDegreeTable b r).length ≤ 1) (q : Int)
    (x : FilteredPage (monomialComplex b.word) (fun s => s.bidegree.2) r q) :
    x.differential = FilteredPage.zero (monomialComplex b.word) (fun s => s.bidegree.2) r (q+r) := by
  apply Classical.byContradiction
  intro target
  have source : x ≠ FilteredPage.zero (monomialComplex b.word) (fun s => s.bidegree.2) r q := by
    intro eq
    exact target ((congrArg FilteredPage.differential eq).trans FilteredPage.differential_zero)
  have first := quantum_mem_of_nonzero_pageClass b r q positive x source
  have next := quantum_mem_of_nonzero_pageClass b r (q+r) positive x.differential target
  have size : ((barNatanPageDegreeTable b r).map Prod.snd).length = 1 := by
    have nonempty := List.length_pos_of_mem first
    rw [List.length_map] at nonempty ⊢
    omega
  obtain ⟨j, single⟩ := List.length_eq_one_iff.mp size
  rw [single, List.mem_singleton] at first next
  omega

/-- A cutoff beyond the diagonal width plus two reads the canonical
filtration level from the singleton final page. -/
theorem barNatanPageDegreeTable_stable (b : Braid) (knot : IsKnot b)
    (lo : Int) (width : Nat)
    (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+width)
    (cutoff : Int) (late : (width : Int)+2 < cutoff) :
    ∃ s, barNatanPageDegreeTable b cutoff = [(0,s)] ∧
      ∀ q, canonicalClassAbove b q ↔ q ≤ s := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  have hasDegree (a : c.Index) : c.degree a ∈ homologyDegrees b := List.mem_map_of_mem (c.complete a)
  have gaps (a z : c.Index) (adjacent : (c.degree z).1 = (c.degree a).1+1) :
      (c.degree z).2 - (c.degree a).2 < cutoff := by
    have aBounds := bounds (c.degree a) (hasDegree a)
    have zBounds := bounds (c.degree z) (hasDegree z)
    omega
  obtain ⟨s, single, threshold⟩ := pageDegreeTable_stable c.nodes.length c.nodes c.nodup c.complete (Nat.le_refl _)
    m.transferred c.degree cutoff gaps (transferredOneCoordinate b knot) m.homologicalShift m.raises
    (transferredClass b true) (transferredClass_nonzero b) (transferredClass_in_degree_zero b knot true)
  refine ⟨s, ?_, fun q => m.classAbove_iff.trans (threshold q)⟩
  rw [barNatanPageDegreeTable_eq]
  change (if cutoff ≤ 2 then c.degreeTable else pageDegreeTable c.nodes.length c.nodes m.transferred c.degree cutoff) = _
  rw [ite_eq_right (by omega : ¬ cutoff ≤ 2)]
  exact single

private def ordinaryDiagonals (b : Braid) : List Int :=
  (homologyDegrees b).map (fun g => g.2 - 2*g.1)

private def stabilizationCutoff (b : Braid) : Int :=
  let diagonals := ordinaryDiagonals b
  let width := ((diagonals.max?.getD 0) - (diagonals.min?.getD 0)).toNat
  (width : Int) + 3

/-- Read the canonical filtration level from the last page for a knot. -/
def canonicalLevelByPage (b : Braid) : Option Int :=
  match barNatanPageDegreeTable b (stabilizationCutoff b) with
  | [(0,s)] => some s
  | _ => none

theorem canonicalLevelByPage_spec (b : Braid) (knot : IsKnot b) :
    ∃ s, canonicalLevelByPage b = some s ∧ ∀ q, canonicalClassAbove b q ↔ q ≤ s := by
  let diagonals := ordinaryDiagonals b
  let lo := diagonals.min?.getD 0
  let hi := diagonals.max?.getD 0
  let width := (hi-lo).toNat
  have bounds (g : Int × Int) (member : g ∈ homologyDegrees b) :
      lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+width := by
    have present : g.2 - 2*g.1 ∈ diagonals := List.mem_map_of_mem member
    have lower : lo ≤ g.2 - 2*g.1 := by
      cases found : diagonals.min? with
      | none => exact (List.not_mem_nil ((List.min?_eq_none_iff.mp found) ▸ present)).elim
      | some a => simpa [lo, found] using ((List.min?_eq_some_iff.mp found).2 _ present)
    have upper : g.2 - 2*g.1 ≤ hi := by
      cases found : diagonals.max? with
      | none => exact (List.not_mem_nil ((List.max?_eq_none_iff.mp found) ▸ present)).elim
      | some a => simpa [hi, found] using ((List.max?_eq_some_iff.mp found).2 _ present)
    exact ⟨lower, by dsimp [width]; omega⟩
  obtain ⟨s, table, threshold⟩ := barNatanPageDegreeTable_stable b knot lo width bounds ((width : Int)+3) (by omega)
  have evaluated : canonicalLevelByPage b = some s := by
    unfold canonicalLevelByPage
    change (match barNatanPageDegreeTable b ((width : Int)+3) with
      | [(0,t)] => some t
      | _ => none) = some s
    rw [table]
    rfl
  exact ⟨s, evaluated, threshold⟩

theorem canonicalLevelByPage_eq_some_iff (b : Braid) (knot : IsKnot b) (s : Int) :
    canonicalLevelByPage b = some s ↔ ∀ q, canonicalClassAbove b q ↔ q ≤ s := by
  obtain ⟨t, read, threshold⟩ := canonicalLevelByPage_spec b knot
  constructor
  · intro same
    have eq := Option.some.inj (read.symm.trans same)
    exact eq ▸ threshold
  · intro level
    have le : t ≤ s := (level t).mp ((threshold t).mpr (Int.le_refl _))
    have ge : s ≤ t := (threshold s).mp ((level s).mpr (Int.le_refl _))
    exact read.trans (congrArg some (Int.le_antisymm le ge))

end Jones.Khovanov.Reduction
