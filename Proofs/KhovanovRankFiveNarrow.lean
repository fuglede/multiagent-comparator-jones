import Proofs.KhovanovInstantonFirstDifferential
import Proofs.BarNatanRankFiveMinor
import Proofs.KhovanovSecondPageRank
import Proofs.KhovanovThirdBarNatanDifferential

/-! Rank-five unit Jones tables in diagonal intervals of widths two
and four when the first Bar–Natan differential vanishes. -/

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

theorem rank_five_pairs_of_first_zero (b : Braid) (knot : IsKnot b)
    (rank : (homologyDegrees b).length = 5)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    ∃ (s : Int) (p r : QuantumPair), (homologyDegrees b).Perm [(0,s),p.source,p.target,r.source,r.target] ∧
      (∀ q, canonicalClassAbove b q ↔ q ≤ s) ∧
      4 ≤ p.target.2 - p.source.2 ∧ p.target.2 - p.source.2 ≤ r.target.2 - r.source.2 ∧
      selectedPivotIntervals b = some ((p.source.2,p.target.2),(r.source.2,r.target.2)) := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  have size : c.nodes.length = 5 := by simpa [homologyDegrees, FiniteComplex.degreeTable, c] using rank
  obtain ⟨e,f,s,first,second,table,threshold⟩ :=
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
  have intervals : selectedPivotIntervals b = some ((p.source.2,p.target.2),(r.source.2,r.target.2)) := by
    unfold selectedPivotIntervals
    change (do
      let a ← minimumEntry c.nodes m.transferred (fun x => (c.degree x).2)
      let g ← minimumEntry (a.remaining c.nodes) a.reduced (fun x => (c.degree x.val).2)
      return (((c.degree a.source).2,(c.degree a.target).2),
        ((c.degree g.source.val).2,(c.degree g.target.val).2))) = _
    rw [first]
    change (do
      let g ← minimumEntry (e.remaining c.nodes) e.reduced (fun x => (c.degree x.val).2)
      return (((c.degree e.source).2,(c.degree e.target).2),
        ((c.degree g.source.val).2,(c.degree g.target.val).2))) = _
    rw [second]
    rfl
  exact ⟨s, p, r, table, fun q => m.classAbove_iff.trans (threshold q), firstFour, compare, intervals⟩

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
  obtain ⟨s,p,r,table,level,pGap,order,_⟩ := rank_five_pairs_of_first_zero b knot rank vanishes
  have rGap := Int.le_trans pGap order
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

private theorem width_four_chain (s : Int) (p r : QuantumPair)
    (pGap : p.target.2 - p.source.2 = 4 ∨ p.target.2 - p.source.2 = 6)
    (rGap : r.target.2 - r.source.2 = 4 ∨ r.target.2 - r.source.2 = 6)
    (sixSources : p.target.2 - p.source.2 = 6 → r.target.2 - r.source.2 = 6 →
      p.source.2 - 2*p.source.1 = r.source.2 - 2*r.source.1)
    (nonzero : s ≠ 0) (start : edgeStart p = 0) (join : edgeEnd p = edgeStart r) (finish : edgeEnd r = s) :
    ((s = 8 ∨ s = -8) ∧ p.target.2 - p.source.2 = 4 ∧ r.target.2 - r.source.2 = 4) ∨
      ((s = 2 ∨ s = -2 ∨ s = 10 ∨ s = -10) ∧
        ((p.target.2 - p.source.2 = 4 ∧ r.target.2 - r.source.2 = 6) ∨
          (p.target.2 - p.source.2 = 6 ∧ r.target.2 - r.source.2 = 4))) := by
  by_cases pEven : p.source.1 % 2 = 0 <;> by_cases rEven : r.source.1 % 2 = 0 <;>
    simp only [edgeStart, edgeEnd, pEven, rEven, ite_true, ite_false] at start join finish <;>
    rcases pGap with pFour | pSix <;> rcases rGap with rFour | rSix <;>
    first | omega | have sameDiagonal := sixSources pSix rSix; omega

/-- In a diagonal interval of width four, the two selected cancellations
at rank five have quantum increases four and four or four and six. The
pair of increases determines the possible canonical filtration levels. -/
theorem rank_five_width_four_pivots (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+4)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    ∃ (s : Int) (p r : QuantumPair),
      (homologyDegrees b).Perm [(0,s),p.source,p.target,r.source,r.target] ∧
      (∀ q, canonicalClassAbove b q ↔ q ≤ s) ∧
      selectedPivotIntervals b = some ((p.source.2,p.target.2),(r.source.2,r.target.2)) ∧
      p.target.2 - p.source.2 = 4 ∧
      ((s = 0 ∧ p.source.2 = r.source.2 ∧ p.target.2 = r.target.2 ∧
          ((p.source.1 = r.source.1 + 1) ∨ (r.source.1 = p.source.1 + 1))) ∨
        ((s = 8 ∨ s = -8) ∧ r.target.2 - r.source.2 = 4) ∨
        ((s = 2 ∨ s = -2 ∨ s = 10 ∨ s = -10) ∧ r.target.2 - r.source.2 = 6)) := by
  obtain ⟨s,p,r,table,level,minGap,order,intervals⟩ := rank_five_pairs_of_first_zero b knot rank vanishes
  have pairBound (pair : QuantumPair) (source : pair.source ∈ homologyDegrees b)
      (target : pair.target ∈ homologyDegrees b) (rise : 4 ≤ pair.target.2 - pair.source.2) :
      (pair.target.2 - pair.source.2 = 4 ∨ pair.target.2 - pair.source.2 = 6) ∧
        (pair.target.2 - pair.source.2 = 6 → pair.source.2 - 2*pair.source.1 = lo) := by
    have sourceBound := bounds _ source
    have targetBound := bounds _ target
    have sourceEven := homology_degree_quantum_even b knot source
    have targetEven := homology_degree_quantum_even b knot target
    have adjacent := pair.adjacent
    omega
  have pSource := table.mem_iff.mpr (show p.source ∈ [(0,s),p.source,p.target,r.source,r.target] by simp)
  have pTarget := table.mem_iff.mpr (show p.target ∈ [(0,s),p.source,p.target,r.source,r.target] by simp)
  have rSource := table.mem_iff.mpr (show r.source ∈ [(0,s),p.source,p.target,r.source,r.target] by simp)
  have rTarget := table.mem_iff.mpr (show r.target ∈ [(0,s),p.source,p.target,r.source,r.target] by simp)
  obtain ⟨pGap,pSix⟩ := pairBound p pSource pTarget minGap
  obtain ⟨rGap,rSix⟩ := pairBound r rSource rTarget (Int.le_trans minGap order)
  have balance (q : Int) : p.eulerContribution q + r.eulerContribution q = oneCoefficient q - indicator q s := by
    simpa [indicator] using unit_jones_pairing_balance b unit (pairs := [p,r]) table q
  refine ⟨s,p,r,table,level,intervals,?_⟩
  by_cases zero : s = 0
  · have cancel (q : Int) : p.eulerContribution q + r.eulerContribution q = 0 := by
      simpa [zero, oneCoefficient, indicator, eq_comm] using balance q
    obtain ⟨low,high⟩ := two_pairs_same_quantum_endpoints p r cancel
    have opposite : p.source.1 % 2 ≠ r.source.1 % 2 := by
      intro same
      have noSelf : p.target.2 ≠ p.source.2 := by omega
      have eq := cancel p.source.2
      simp [QuantumPair.eulerContribution,← low,← high,noSelf,paritySign,← same] at eq
      split at eq <;> omega
    have pSourceBound := bounds p.source pSource
    have pTargetBound := bounds p.target pTarget
    have rSourceBound := bounds r.source rSource
    have rTargetBound := bounds r.target rTarget
    have pAdjacent := p.adjacent
    have rAdjacent := r.adjacent
    exact ⟨by omega, .inl ⟨zero, low, high, by omega⟩⟩
  · have flux (q : Int) : indicator q (edgeStart p) - indicator q (edgeEnd p) +
        (indicator q (edgeStart r) - indicator q (edgeEnd r)) = indicator q 0 - indicator q s := by
      simpa [contribution_eq_edge,oneCoefficient,indicator,eq_comm] using balance q
    have sixSources (hp : p.target.2 - p.source.2 = 6) (hr : r.target.2 - r.source.2 = 6) :=
      (pSix hp).trans (rSix hr).symm
    rcases two_edge_chain _ _ _ _ s (edge_not_loop p) (edge_not_loop r) zero flux with
      ⟨start,join,finish⟩ | ⟨start,join,finish⟩
    · have possibilities := width_four_chain s p r pGap rGap sixSources zero start join finish
      omega
    · have possibilities := width_four_chain s r p rGap pGap
        (fun hr hp => (sixSources hp hr).symm) zero start join finish
      omega

private theorem selectedPivotIntervals_entries (b : Braid) {u v : Int × Int}
    (intervals : selectedPivotIntervals b = some (u,v)) :
    let c := (braidNormalForm b).terminal
    let m := braidFilteredModel b
    ∃ (e : Entry m.transferred) (f : Entry e.reduced),
      minimumEntry c.nodes m.transferred (fun a => (c.degree a).2) = some e ∧
      minimumEntry (e.remaining c.nodes) e.reduced (fun a => (c.degree a.val).2) = some f ∧
      ((c.degree e.source).2,(c.degree e.target).2) = u ∧
      ((c.degree f.source.val).2,(c.degree f.target.val).2) = v := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  change (do
    let e ← minimumEntry c.nodes m.transferred (fun x => (c.degree x).2)
    let f ← minimumEntry (e.remaining c.nodes) e.reduced (fun x => (c.degree x.val).2)
      return (((c.degree e.source).2,(c.degree e.target).2),
        ((c.degree f.source.val).2,(c.degree f.target.val).2))) = some (u,v) at intervals
  change ∃ (e : Entry m.transferred) (f : Entry e.reduced), _ ∧ _ ∧ _ ∧ _
  cases first : minimumEntry c.nodes m.transferred (fun x => (c.degree x).2) with
  | none => simp [first] at intervals
  | some e =>
    rw [first] at intervals
    change (do
      let f ← minimumEntry (e.remaining c.nodes) e.reduced (fun x => (c.degree x.val).2)
      return (((c.degree e.source).2,(c.degree e.target).2),
        ((c.degree f.source.val).2,(c.degree f.target.val).2))) = _ at intervals
    cases second : minimumEntry (e.remaining c.nodes) e.reduced (fun x => (c.degree x.val).2) with
    | none => simp [second] at intervals
    | some f =>
      rw [second] at intervals
      have ends := Option.some.inj intervals
      exact ⟨e, f, rfl, second, congrArg Prod.fst ends, congrArg Prod.snd ends⟩

/-- At rank five and diagonal width at most four, the second Bar–Natan
differential is nonzero if the first one vanishes. -/
theorem rank_five_width_four_second_nonzero (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+4)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    ∃ degree h, (ofBraid b).hasDegree degree h ∧ secondDifferential vanishes h ≠ (ofBraid b).differential.zeroClass := by
  obtain ⟨_,_,_,_,_,intervals,four,_⟩ := rank_five_width_four_pivots b knot unit rank lo bounds vanishes
  obtain ⟨e,_,_,_,ends,_⟩ := selectedPivotIntervals_entries b intervals
  have gap := congrArg (fun x : Int × Int => x.2 - x.1) ends
  exact ⟨_, _, (braidNormalForm b).classOfBasis_hasDegree e.source,
    secondDifferential_nonzero_of_transferred_gap_four b knot vanishes e.nonzero (gap.trans four)⟩

/-- For a unit-Jones knot at rank five and diagonal width at most four,
the homology after the second differential has rank one or three,
according to the canonical filtration level. -/
theorem rank_five_width_four_rank_after_second (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+4)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    ∃ s : Int, (∀ q, canonicalClassAbove b q ↔ q ≤ s) ∧
      (((s = 0 ∨ s = 8 ∨ s = -8) ∧ rankAfterSecondDifferential b = 1) ∨
        ((s = 2 ∨ s = -2 ∨ s = 10 ∨ s = -10) ∧ rankAfterSecondDifferential b = 3)) := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  let quantum (a : c.Index) := (c.degree a).2
  have size : c.nodes.length = 5 := by simpa [homologyDegrees, FiniteComplex.degreeTable, c] using rank
  obtain ⟨s,_,r,_,level,intervals,firstFour,shape⟩ :=
    rank_five_width_four_pivots b knot unit rank lo bounds vanishes
  obtain ⟨e,f,selected,selectedNext,firstEnds,secondEnds⟩ := selectedPivotIntervals_entries b intervals
  have firstGap : quantum e.target - quantum e.source = 4 :=
    (congrArg (fun x : Int × Int => x.2 - x.1) firstEnds).trans firstFour
  have secondGap : quantum f.target.val - quantum f.source.val = r.target.2 - r.source.2 :=
    congrArg (fun x : Int × Int => x.2 - x.1) secondEnds
  have count := countLeadingPivots_of_five c.nodup c.complete size selected selectedNext firstGap
  have after : rankAfterSecondDifferential b = 5 - 2 * (if r.target.2 - r.source.2 = 4 then 2 else 1) := by
    change c.nodes.length - 2 * countLeadingPivots c.nodes.length c.nodes m.transferred quantum 4 = _
    rw [size, count, secondGap]
  refine ⟨s, level, ?_⟩
  rcases shape with ⟨zero, sameStart, sameEnd, _⟩ | ⟨eight, four⟩ | ⟨other, six⟩
  · have four : r.target.2 - r.source.2 = 4 := by omega
    exact .inl ⟨.inl zero, by simpa [four] using after⟩
  · exact .inl ⟨.inr eight, by simpa [four] using after⟩
  · exact .inr ⟨other, by simpa [six] using after⟩

/-- The page tables at quantum cutoffs four and six have the predicted
ranks for a unit-Jones knot at rank five and diagonal width at most
four. The rank has stabilized by cutoff seven. -/
theorem rank_five_width_four_page_lengths (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+4)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    (barNatanPageDegreeTable b 4).length = 5 ∧
      (barNatanPageDegreeTable b 6).length = rankAfterSecondDifferential b ∧
      ∀ cutoff : Int, 7 ≤ cutoff → (barNatanPageDegreeTable b cutoff).length = 1 := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  let quantum (a : c.Index) := (c.degree a).2
  have size : c.nodes.length = 5 := by simpa [homologyDegrees, FiniteComplex.degreeTable, c] using rank
  obtain ⟨_,_,r,_,_,intervals,firstFour,shape⟩ :=
    rank_five_width_four_pivots b knot unit rank lo bounds vanishes
  obtain ⟨e,f,selected,selectedNext,firstEnds,secondEnds⟩ := selectedPivotIntervals_entries b intervals
  have firstGap : quantum e.target - quantum e.source = 4 :=
    (congrArg (fun x : Int × Int => x.2 - x.1) firstEnds).trans firstFour
  have secondGap : quantum f.target.val - quantum f.source.val = r.target.2 - r.source.2 :=
    congrArg (fun x : Int × Int => x.2 - x.1) secondEnds
  have secondCases : r.target.2 - r.source.2 = 4 ∨ r.target.2 - r.source.2 = 6 := by omega
  have table (cutoff : Int) : (barNatanPageDegreeTable b cutoff).length =
      if 4 < cutoff then if r.target.2 - r.source.2 < cutoff then 1 else 3 else 5 := by
    rw [barNatanPageDegreeTable_eq]
    change (if cutoff ≤ 2 then c.degreeTable else pageDegreeTable c.nodes.length c.nodes m.transferred c.degree cutoff).length = _
    by_cases small : cutoff ≤ 2
    · rw [ite_eq_left small, ite_eq_right (by omega : ¬ 4 < cutoff)]
      simpa [FiniteComplex.degreeTable] using size
    · rw [ite_eq_right small, size, pageDegreeTable_length_of_five c.nodup c.complete size selected selectedNext cutoff]
      change (if quantum e.target - quantum e.source < cutoff then
        if quantum f.target.val - quantum f.source.val < cutoff then 1 else 3 else 5) = _
      rw [firstGap, secondGap]
  have count := countLeadingPivots_of_five c.nodup c.complete size selected selectedNext firstGap
  have calculated : rankAfterSecondDifferential b = 5 - 2 * (if r.target.2 - r.source.2 = 4 then 2 else 1) := by
    change c.nodes.length - 2 * countLeadingPivots c.nodes.length c.nodes m.transferred quantum 4 = _
    rw [size, count, secondGap]
  refine ⟨by simpa using table 4, ?_, ?_⟩
  · rw [table 6, calculated]
    rcases secondCases with four | six
    · simp [four]
    · simp [six]
  · intro cutoff high
    rw [table cutoff, ite_eq_left (by omega : 4 < cutoff), ite_eq_left (by omega : r.target.2 - r.source.2 < cutoff)]

/-- The actual filtration-increase-six differential is nonzero
exactly in the rank-three branch after the second differential. -/
theorem rank_five_width_four_third_nonzero_iff (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+4)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    let c := monomialComplex b.word
    let quantum (s : ConcreteCube.State b.word) := s.bidegree.2
    (∃ (q : Int) (x : FilteredPage c quantum 6 q), x.differential ≠ FilteredPage.zero c quantum 6 (q+6)) ↔
      rankAfterSecondDifferential b = 3 := by
  obtain ⟨_, sixPage, stable⟩ := rank_five_width_four_page_lengths b knot unit rank lo bounds vanishes
  obtain ⟨_, _, branches⟩ := rank_five_width_four_rank_after_second b knot unit rank lo bounds vanishes
  constructor
  · rintro ⟨q,x,active⟩
    rcases branches with ⟨_, one⟩ | ⟨_, three⟩
    · have small : (barNatanPageDegreeTable b 6).length ≤ 1 := by omega
      exact (active (page_differential_zero_of_table_length_le_one b 6 (by decide) small q x)).elim
    · exact three
  · intro three
    apply exists_nonzero_page_differential_of_length_change b 6 (by decide)
    have sevenPage := stable 7 (by decide)
    show (barNatanPageDegreeTable b 6).length ≠ (barNatanPageDegreeTable b 7).length
    omega

/-- At rank five and diagonal width at most four, the canonical level
decides whether the third differential is nonzero. -/
theorem rank_five_width_four_third_nonzero_iff_level (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+4)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass)
    (s : Int) (level : ∀ q, canonicalClassAbove b q ↔ q ≤ s) :
    let c := monomialComplex b.word
    let quantum (a : ConcreteCube.State b.word) := a.bidegree.2
    (∃ (q : Int) (x : FilteredPage c quantum 6 q), x.differential ≠ FilteredPage.zero c quantum 6 (q+6)) ↔
      s = 2 ∨ s = -2 ∨ s = 10 ∨ s = -10 := by
  obtain ⟨t, measured, branches⟩ := rank_five_width_four_rank_after_second b knot unit rank lo bounds vanishes
  have le : s ≤ t := (measured s).mp ((level s).mpr (Int.le_refl _))
  have ge : t ≤ s := (level t).mp ((measured t).mpr (Int.le_refl _))
  have same : t = s := Int.le_antisymm ge le
  subst t
  refine (rank_five_width_four_third_nonzero_iff b knot unit rank lo bounds vanishes).trans ?_
  omega

/-- The levels admitting a nonzero third differential admit exactly
the corresponding three-term quantum correction witnesses. -/
theorem rank_five_width_four_third_correction_iff_level (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+4)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass)
    (s : Int) (level : ∀ q, canonicalClassAbove b q ↔ q ≤ s) :
    (∃ q, Nonempty (ThirdCorrection b.word q)) ↔ s = 2 ∨ s = -2 ∨ s = 10 ∨ s = -10 := by
  have classify := rank_five_width_four_third_nonzero_iff_level b knot unit rank lo bounds vanishes s level
  constructor
  · rintro ⟨q, ⟨certificate⟩⟩
    obtain ⟨x, active⟩ := certificate.nonzero_differential
    exact classify.mp ⟨q,x,active⟩
  · intro allowed
    obtain ⟨q,x,active⟩ := classify.mpr allowed
    exact ⟨q,thirdCorrection_of_nonzero_differential b knot q x active⟩

/-- If three classes survive the second differential in this width
range, the remaining transferred complex has a nonzero differential
entirely in quantum increase six. -/
theorem rank_five_width_four_remaining_increase_six (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+4)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass)
    (three : rankAfterSecondDifferential b = 3) :
    let c := (braidNormalForm b).terminal
    let m := braidFilteredModel b
    ∃ (e : Entry m.transferred) (f : Entry e.reduced),
      (c.degree e.target).2 - (c.degree e.source).2 = 4 ∧
      minimumEntry c.nodes m.transferred (fun a => (c.degree a).2) = some e ∧
      minimumEntry (e.remaining c.nodes) e.reduced (fun a => (c.degree a.val).2) = some f ∧
      ∀ a z : e.Surviving, e.reduced.d (basis a) z = true →
        (c.degree z.val).2 - (c.degree a.val).2 = 6 := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  let quantum (a : c.Index) := (c.degree a).2
  have size : c.nodes.length = 5 := by simpa [homologyDegrees, FiniteComplex.degreeTable, c] using rank
  obtain ⟨_,_,r,_,_,intervals,firstFour,shape⟩ :=
    rank_five_width_four_pivots b knot unit rank lo bounds vanishes
  obtain ⟨e,f,selected,selectedNext,firstEnds,secondEnds⟩ := selectedPivotIntervals_entries b intervals
  have firstGap : quantum e.target - quantum e.source = 4 :=
    (congrArg (fun x : Int × Int => x.2 - x.1) firstEnds).trans firstFour
  have secondGap : quantum f.target.val - quantum f.source.val = r.target.2 - r.source.2 :=
    congrArg (fun x : Int × Int => x.2 - x.1) secondEnds
  have count := countLeadingPivots_of_five c.nodup c.complete size selected selectedNext firstGap
  change c.nodes.length - 2 * countLeadingPivots c.nodes.length c.nodes m.transferred quantum 4 = 3 at three
  rw [size, count, secondGap] at three
  have six : quantum f.target.val - quantum f.source.val = 6 := by
    have notFour : r.target.2 - r.source.2 ≠ 4 := fun four => by simp [four] at three
    rcases shape with ⟨_, start, finish, _⟩ | ⟨_, four⟩ | ⟨_, six⟩
    · omega
    · exact (notFour four).elim
    · exact secondGap.trans six
  let homological (a : c.Index) := (c.degree a).1
  have shift : RaisesDegree (fun a : e.Surviving => homological a.val) e.reduced :=
    e.reduced_raises_degree (degree_nonzero m.homologicalShift e.nonzero) m.homologicalShift
  have inRest (s : e.Surviving) : s ∈ e.remaining c.nodes := (e.mem_remaining c.nodes s).mpr (c.complete s.val)
  have diagonal (a : c.Index) := bounds (c.degree a) (List.mem_map_of_mem (c.complete a))
  refine ⟨e,f,firstGap,selected,selectedNext,?_⟩
  intro a z active
  have lower := minimumEntry_bound inRest selectedNext (fun a => homological a.val) shift active
  change quantum f.target.val - quantum f.source.val ≤ quantum z.val - quantum a.val at lower
  have h := degree_nonzero shift active
  have aBound := diagonal a.val
  have zBound := diagonal z.val
  change homological z.val = homological a.val + 1 at h
  change lo ≤ quantum a.val - 2*homological a.val ∧ quantum a.val - 2*homological a.val ≤ lo+4 at aBound
  change lo ≤ quantum z.val - 2*homological z.val ∧ quantum z.val - 2*homological z.val ≤ lo+4 at zBound
  change quantum z.val - quantum a.val = 6
  omega

/-- A rank-five unit-Jones candidate in diagonal width four has a packed
certificate for the second Bar–Natan differential under the instanton
comparisons, which force the first differential to vanish. -/
theorem rank_five_width_four_checked_correction_of_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (lo : Int)
    (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2*g.1 ∧ g.2 - 2*g.1 ≤ lo+4)
    (reduced : SmallRank.ReducedInstComparison b)
    (unreduced : SmallRank.UnreducedInstComparison b reduced.alexanderBasis) :
    ∃ degree source middle target dual, checkSecondCorrection b degree source middle target dual = true := by
  obtain ⟨rank, _, _, _⟩ :=
    SmallRank.ranks_of_small_instanton_comparisons b knot unit nontrivial small reduced unreduced
  let vanishes := SmallRank.firstDifferential_eq_zero_of_instanton_comparisons b knot unit nontrivial small reduced unreduced
  obtain ⟨degree, h, graded, nonzero⟩ := rank_five_width_four_second_nonzero b knot unit rank lo bounds vanishes
  obtain ⟨source, middle, target, dual, accepted⟩ :=
    exists_checked_correction_of_secondDifferential b degree vanishes (h := h) graded nonzero
  exact ⟨degree,source,middle,target,dual,accepted⟩

end Jones.Khovanov.Reduction
