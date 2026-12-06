import Proofs.BarNatanReducedModel
import Proofs.KhovanovLeadingPivot
import Proofs.KhovanovPageNormalForm

/-! Compute the quantum dimensions of the concrete reduced Bar–Natan
pages from the transferred ordinary homology basis. -/

namespace Jones.Khovanov.Reduction

open Pivot BarNatanConjugation

/-- Compute the surviving degrees at a positive quantum cutoff,
starting with the ordinary homology table. -/
def barNatanPageDegreeTable (b : Braid) (cutoff : Int) : BigradedBasis :=
  let c := (braidNormalForm b).terminal
  if cutoff ≤ 2 then c.degreeTable
  else pageDegreeTable c.nodes.length c.nodes (braidFilteredModel b).transferred c.degree cutoff

/-- Each quantum multiplicity of the computed table is the dimension
of the corresponding concrete reduced Bar–Natan page quotient. -/
theorem barNatanPageDegreeTable_rank (b : Braid) (cutoff q : Int) (positive : 0 < cutoff) :
    HasPageRank (monomialComplex b.word) (fun s => s.bidegree.2) cutoff q
      ((barNatanPageDegreeTable b cutoff).countP fun g => g.2 == q) := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  apply (m.pageRank_iff positive).mpr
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

end Jones.Khovanov.Reduction
