import Proofs.KhovanovInstantonFirstDifferential
import Proofs.BarNatanRankFiveMinor
import Proofs.KhovanovBarNatanFirstPage
import Proofs.KhovanovHomologyQuantumParity

/-! A rank-five unit Jones table in two neighboring diagonals when the
first Bar–Natan differential vanishes. -/

namespace Jones.Khovanov.Reduction

open Pivot BarNatanConjugation

private def edgeStart (p : QuantumPair) : Int :=
  if p.source.1 % 2 = 0 then p.source.2 else p.target.2

private def edgeEnd (p : QuantumPair) : Int :=
  if p.source.1 % 2 = 0 then p.target.2 else p.source.2

private def indicator (q x : Int) : Int := if x = q then 1 else 0

private theorem edge_not_loop (p : QuantumPair) : edgeStart p ≠ edgeEnd p := by
  have rise := p.quantumRise
  by_cases even : p.source.1 % 2 = 0 <;> simp [edgeStart,edgeEnd,even] <;> omega

private theorem contribution_eq_edge (p : QuantumPair) (q : Int) :
    p.eulerContribution q = indicator q (edgeStart p) - indicator q (edgeEnd p) := by
  by_cases even : p.source.1 % 2 = 0
  · simp [QuantumPair.eulerContribution, paritySign,edgeStart,edgeEnd,indicator,even]
  · simp [QuantumPair.eulerContribution, paritySign,edgeStart,edgeEnd,indicator,even]
    omega

private theorem pair_quanta_perm (p : QuantumPair) :
    (p.degrees.map Prod.snd).Perm [edgeStart p,edgeEnd p] := by
  by_cases even : p.source.1 % 2 = 0
  · simp [QuantumPair.degrees,edgeStart,edgeEnd,even]
  · simpa [QuantumPair.degrees,edgeStart,edgeEnd,even] using
      List.Perm.swap p.target.2 p.source.2 []

private theorem finish_edge_chain (b c d s : Int) (different : c ≠ d)
    (remainingBalance : ∀ q, indicator q c - indicator q d = indicator q b - indicator q s) :
    b = c ∧ d = s := by
  have join : b = c := by
    by_cases same : b = c
    · exact same
    · have atC := remainingBalance c
      simp [indicator,Ne.symm different,same] at atC
      split at atC <;> omega
  subst b
  have last : d = s := by
    by_cases same : s = d
    · exact same.symm
    · have atD := remainingBalance d
      simp [indicator,different,same] at atD
  exact ⟨rfl,last⟩

private theorem two_edge_chain (a b c d s : Int) (first : a ≠ b) (second : c ≠ d)
    (nonzero : s ≠ 0)
    (balance : ∀ q, indicator q a - indicator q b + (indicator q c - indicator q d) =
      indicator q 0 - indicator q s) :
    (a = 0 ∧ b = c ∧ d = s) ∨ (c = 0 ∧ d = a ∧ b = s) := by
  by_cases startsAtZero : a = 0
  · left
    subst a
    refine ⟨rfl, finish_edge_chain b c d s second (fun q => ?_)⟩
    have eq := balance q
    omega
  · have otherStartsAtZero : c = 0 := by
      by_cases other : c = 0
      · exact other
      · have atZero := balance 0
        simp [indicator,startsAtZero,other,nonzero] at atZero
        split at atZero <;> split at atZero <;> omega
    right
    subst c
    refine ⟨rfl, finish_edge_chain d a b s first (fun q => ?_)⟩
    have eq := balance q
    omega

private theorem rank_five_pairs_of_first_zero (b : Braid) (knot : IsKnot b)
    (rank : (homologyDegrees b).length = 5)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    ∃ (s : Int) (p r : QuantumPair), (homologyDegrees b).Perm [(0,s),p.source,p.target,r.source,r.target] ∧
      (∀ q, canonicalClassAbove b q ↔ q ≤ s) ∧
      4 ≤ p.target.2 - p.source.2 ∧ 4 ≤ r.target.2 - r.source.2 := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  have size : c.nodes.length = 5 := by simpa [homologyDegrees, FiniteComplex.degreeTable, c] using rank
  obtain ⟨e,f,s,first,_,table,threshold⟩ :=
    rank_five_selected_pivots c.nodes c.nodup c.complete size c.degree (transferredOneCoordinate b knot)
      m.homologicalShift m.raises (transferredClass_nonzero b) (transferredClass_in_degree_zero b knot true)
  have sourceEven := homology_degree_quantum_even b knot (g := c.degree e.source)
    (table.mem_iff.mpr (by simp))
  have targetEven := homology_degree_quantum_even b knot (g := c.degree e.target)
    (table.mem_iff.mpr (by simp))
  have notTwo : (c.degree e.target).2 - (c.degree e.source).2 ≠ 2 := fun exactTwo =>
    (firstDifferential_nonzero_of_transferred_gap_two b e.nonzero exactTwo) (vanishes _)
  have two := gap_nonzero m.raises e.nonzero
  change 2 ≤ (c.degree e.target).2 - (c.degree e.source).2 at two
  have firstFour : 4 ≤ (c.degree e.target).2 - (c.degree e.source).2 := by omega
  have adjacent := degree_nonzero m.homologicalShift e.nonzero
  have secondAdjacent := degree_nonzero (e.reduced_raises_degree adjacent m.homologicalShift) f.nonzero
  have rise : RaisesFiltration (fun a : e.Surviving => (c.degree a.val).2)
      ((c.degree e.target).2 - (c.degree e.source).2) e.reduced :=
    selected_reduced_raises c.nodup c.complete m.homologicalShift first
  have compare := gap_nonzero rise f.nonzero
  change (c.degree e.target).2 - (c.degree e.source).2 ≤
    (c.degree f.target.val).2 - (c.degree f.source.val).2 at compare
  let p : QuantumPair := ⟨c.degree e.source, c.degree e.target, adjacent, by omega⟩
  let r : QuantumPair := ⟨c.degree f.source.val, c.degree f.target.val, secondAdjacent, by omega⟩
  exact ⟨s, p, r, table, fun q => m.classAbove_iff.trans (threshold q), firstFour,
    Int.le_trans firstFour compare⟩

private theorem pair_in_two_diagonals (p : QuantumPair) (lo : Int)
    (source : lo ≤ p.source.2 - 2*p.source.1 ∧ p.source.2 - 2*p.source.1 ≤ lo+2)
    (target : lo ≤ p.target.2 - 2*p.target.1 ∧ p.target.2 - 2*p.target.1 ≤ lo+2)
    (gap : 4 ≤ p.target.2 - p.source.2) :
    p.source.2 - 2*p.source.1 = lo ∧ p.target.2 - 2*p.target.1 = lo+2 ∧ p.target.2 = p.source.2+4 := by
  have adjacent := p.adjacent
  omega

def positiveNarrowTable : BigradedBasis := [(-4,0),(-3,4),(-2,4),(-1,8),(0,8)]
def negativeNarrowTable : BigradedBasis := [(0,-8),(1,-8),(2,-4),(3,-4),(4,0)]

private theorem directed_pairs_shape (s lo : Int) (p r : QuantumPair)
    (pLow : p.source.2 - 2*p.source.1 = lo) (rLow : r.source.2 - 2*r.source.1 = lo)
    (pGap : p.target.2 = p.source.2 + 4) (rGap : r.target.2 = r.source.2 + 4)
    (survivor : lo ≤ s ∧ s ≤ lo+2) (nonzero : s ≠ 0)
    (start : edgeStart p = 0) (join : edgeEnd p = edgeStart r) (finish : edgeEnd r = s) :
    (s = 8 ∧ [(0,s),p.source,p.target,r.source,r.target].Perm positiveNarrowTable) ∨
      (s = -8 ∧ [(0,s),p.source,p.target,r.source,r.target].Perm negativeNarrowTable) := by
  have pAdjacent := p.adjacent
  have rAdjacent := r.adjacent
  by_cases pEven : p.source.1 % 2 = 0 <;> by_cases rEven : r.source.1 % 2 = 0 <;>
    simp only [edgeStart, edgeEnd, pEven, rEven, ite_true, ite_false] at start join finish
  · have sEq : s = 8 := by omega
    have loEq : lo = 8 := by omega
    have ps : p.source = (-4,0) := Prod.ext (by omega) start
    have pt : p.target = (-3,4) := Prod.ext (by omega) (by omega)
    have rs : r.source = (-2,4) := Prod.ext (by omega) (by omega)
    have rt : r.target = (-1,8) := Prod.ext (by omega) (by omega)
    refine .inl ⟨sEq, ?_⟩
    rw [sEq, ps, pt, rs, rt]
    decide
  · exact (nonzero (by omega)).elim
  · exact (nonzero (by omega)).elim
  · have sEq : s = -8 := by omega
    have loEq : lo = -10 := by omega
    have ps : p.source = (3,-4) := Prod.ext (by omega) (by omega)
    have pt : p.target = (4,0) := Prod.ext (by omega) start
    have rs : r.source = (1,-8) := Prod.ext (by omega) (by omega)
    have rt : r.target = (2,-4) := Prod.ext (by omega) (by omega)
    refine .inr ⟨sEq, ?_⟩
    rw [sEq, ps, pt, rs, rt]
    decide

/-- A rank-five unit-Jones knot in two neighboring reduced diagonals
with zero first differential has one of two reflected bidegree tables.
Its canonical filtration level is respectively eight or minus eight. -/
theorem rank_five_narrow_shape_of_first_zero (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (narrow : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+2)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    ((homologyDegrees b).Perm positiveNarrowTable ∧ ∀ q, canonicalClassAbove b q ↔ q ≤ 8) ∨
      ((homologyDegrees b).Perm negativeNarrowTable ∧ ∀ q, canonicalClassAbove b q ↔ q ≤ -8) := by
  obtain ⟨s,p,r,table,level,pGap,rGap⟩ := rank_five_pairs_of_first_zero b knot rank vanishes
  have shape (pair : QuantumPair) (source : pair.source ∈ homologyDegrees b) (target : pair.target ∈ homologyDegrees b)
      (rise : 4 ≤ pair.target.2 - pair.source.2) := pair_in_two_diagonals pair lo (narrow _ source) (narrow _ target) rise
  obtain ⟨pLow,_,pFour⟩ := shape p (table.mem_iff.mpr (by simp)) (table.mem_iff.mpr (by simp)) pGap
  obtain ⟨rLow,_,rFour⟩ := shape r (table.mem_iff.mpr (by simp)) (table.mem_iff.mpr (by simp)) rGap
  have survivor := narrow (0,s) (table.mem_iff.mpr (by simp))
  change lo ≤ s - 2*0 ∧ s - 2*0 ≤ lo+2 at survivor
  have within : lo ≤ s ∧ s ≤ lo+2 := by omega
  have balance (q : Int) : p.eulerContribution q + r.eulerContribution q = oneCoefficient q - indicator q s := by
    have h := unit_jones_pairing_balance b unit (pairs := [p,r]) table q
    simpa [indicator] using h
  have nonzero : s ≠ 0 := by
    intro eq
    have cancel (q : Int) : p.eulerContribution q + r.eulerContribution q = 0 := by
      simpa [eq, oneCoefficient, indicator, eq_comm] using balance q
    obtain ⟨low,high⟩ := two_pairs_same_quantum_endpoints p r cancel
    have homological : p.source.1 = r.source.1 := by omega
    have h := cancel p.source.2
    have noSelf : p.target.2 ≠ p.source.2 := by omega
    simp [QuantumPair.eulerContribution, ← low, ← high, noSelf, homological, paritySign] at h
    split at h <;> omega
  have flux (q : Int) : indicator q (edgeStart p) - indicator q (edgeEnd p) +
      (indicator q (edgeStart r) - indicator q (edgeEnd r)) = indicator q 0 - indicator q s := by
    simpa [contribution_eq_edge, oneCoefficient, indicator, eq_comm] using balance q
  have candidate : (s = 8 ∧ (homologyDegrees b).Perm positiveNarrowTable) ∨
      (s = -8 ∧ (homologyDegrees b).Perm negativeNarrowTable) := by
    rcases two_edge_chain _ _ _ _ s (edge_not_loop p) (edge_not_loop r) nonzero flux with ⟨start,join,finish⟩ | ⟨start,join,finish⟩
    · rcases directed_pairs_shape s lo p r pLow rLow pFour rFour within nonzero start join finish with ⟨h, perm⟩ | ⟨h, perm⟩
      · exact .inl ⟨h, table.trans perm⟩
      · exact .inr ⟨h, table.trans perm⟩
    · have swapped : (homologyDegrees b).Perm [(0,s),r.source,r.target,p.source,p.target] :=
        table.trans ((List.perm_append_comm (l₁ := [p.source,p.target]) (l₂ := [r.source,r.target])).cons (0,s))
      rcases directed_pairs_shape s lo r p rLow pLow rFour pFour within nonzero start join finish with ⟨h, perm⟩ | ⟨h, perm⟩
      · exact .inl ⟨h, swapped.trans perm⟩
      · exact .inr ⟨h, swapped.trans perm⟩
  rcases candidate with ⟨h,perm⟩ | ⟨h,perm⟩
  · exact .inl ⟨perm, by simpa only [h] using level⟩
  · exact .inr ⟨perm, by simpa only [h] using level⟩

/-- The first differential is nonzero if the writhe bounds exclude both
narrow rank-five canonical levels. -/
theorem firstDifferential_nonzero_of_narrow_writhe (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5) (lo : Int)
    (narrow : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+2)
    (lower : -7 ≤ writhe b.word - b.gaps) (upper : writhe b.word + b.gaps ≤ 7) :
    ∃ h : (ofBraid b).differential.Homology, firstDifferential h ≠ (ofBraid b).differential.zeroClass := by
  apply Classical.byContradiction
  intro noWitness
  have vanishes (h : (ofBraid b).differential.Homology) :
      firstDifferential h = (ofBraid b).differential.zeroClass :=
    Classical.byContradiction fun nonzero => noWitness ⟨h, nonzero⟩
  rcases rank_five_narrow_shape_of_first_zero b knot unit rank lo narrow vanishes with ⟨_, level⟩ | ⟨_, level⟩
  · have bound := canonical_classAbove_le_writhe_add_gaps b ((level 8).mpr (Int.le_refl 8))
    omega
  · have bound := (level _).mp (canonical_above_writhe_sub_gaps b knot)
    omega

theorem firstDifferential_certificate_of_narrow_writhe (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5) (lo : Int)
    (narrow : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+2)
    (lower : -7 ≤ writhe b.word - b.gaps) (upper : writhe b.word + b.gaps ≤ 7) :
    ∃ certificate, findAnyFirstDifferential b = some certificate ∧
      checkFirstDifferential b certificate.degree certificate.source certificate.target certificate.dual = true := by
  cases found : findAnyFirstDifferential b with
  | none =>
    obtain ⟨h, nonzero⟩ := firstDifferential_nonzero_of_narrow_writhe b knot unit rank lo narrow lower upper
    exact (nonzero ((findAnyFirstDifferential_eq_none_iff b).mp found h)).elim
  | some certificate => exact ⟨certificate, rfl, findAnyFirstDifferential_verified b found⟩

/-- In the narrow rank-five writhe interval, unreduced rational homology
has room for at most eight independent classes. -/
theorem unreduced_rational_rank_le_eight_of_narrow_writhe (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5) (lo : Int)
    (narrow : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+2)
    (lower : -7 ≤ writhe b.word - b.gaps) (upper : writhe b.word + b.gaps ≤ 7)
    {r : Nat} (cycles : Fin r → UnreducedCube.State b.word → Rat)
    (classes : UnreducedCube.IndependentRationalCycles b.word cycles) : r ≤ 8 := by
  obtain ⟨h, nonzero⟩ := firstDifferential_nonzero_of_narrow_writhe b knot unit rank lo narrow lower upper
  have deficit := rational_rank_deficit_of_firstDifferential b h nonzero cycles classes
  omega

/-- The instanton comparisons force one of the two narrow rank-five tables
for every nontrivial unit-Jones candidate of reduced mod-two rank at most five. -/
theorem rank_five_narrow_shape_of_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (lo : Int)
    (narrow : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+2)
    (reduced : SmallRank.ReducedInstComparison b)
    (unreduced : SmallRank.UnreducedInstComparison b reduced.alexanderBasis) :
    ((homologyDegrees b).Perm positiveNarrowTable ∧ ∀ q, canonicalClassAbove b q ↔ q ≤ 8) ∨
      ((homologyDegrees b).Perm negativeNarrowTable ∧ ∀ q, canonicalClassAbove b q ↔ q ≤ -8) := by
  obtain ⟨rank, _, _, _⟩ :=
    SmallRank.ranks_of_small_instanton_comparisons b knot unit nontrivial small reduced unreduced
  exact rank_five_narrow_shape_of_first_zero b knot unit rank lo narrow
    (SmallRank.firstDifferential_eq_zero_of_instanton_comparisons b knot unit nontrivial small reduced unreduced)

/-- The writhe bounds exclude either narrow candidate when the canonical
filtration interval is contained in the integers from minus seven to seven. -/
theorem unknot_of_unit_jones_narrow_of_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (small : (homologyDegrees b).length ≤ 5) (lo : Int)
    (narrow : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+2)
    (lower : -7 ≤ writhe b.word - b.gaps) (upper : writhe b.word + b.gaps ≤ 7)
    (reduced : SmallRank.ReducedInstComparison b)
    (unreduced : SmallRank.UnreducedInstComparison b reduced.alexanderBasis) : IsUnknot b := by
  apply Classical.byContradiction
  intro nontrivial
  obtain ⟨rank, _, ten, _⟩ :=
    SmallRank.ranks_of_small_instanton_comparisons b knot unit nontrivial small reduced unreduced
  obtain ⟨cycles, independent⟩ := unreduced.unreducedClasses
  have bound := unreduced_rational_rank_le_eight_of_narrow_writhe b knot unit rank lo narrow lower upper
    cycles independent
  omega

end Jones.Khovanov.Reduction
