import Proofs.BarNatanPairingSupportGraph

/-! Decide directed reachability and reject unsupported zero-survivor pairings. -/

namespace Jones.Khovanov.Reduction

open Pivot

private def eligiblePairs (basis : BigradedBasis) : List QuantumPair :=
  basis.flatMap fun source => basis.filterMap fun target =>
    if h : target.1 = source.1 + 1 ∧ source.2 + 2 ≤ target.2 then
      some ⟨source,target,h.1,h.2⟩
    else none

private theorem mem_eligiblePairs {basis : BigradedBasis} {p : QuantumPair} :
    p ∈ eligiblePairs basis ↔ p.source ∈ basis ∧ p.target ∈ basis := by
  constructor
  · intro member
    obtain ⟨source,inBasis,inChoices⟩ := List.mem_flatMap.mp member
    obtain ⟨target,inBasis',pick⟩ := List.mem_filterMap.mp inChoices
    split at pick
    · cases pick
      exact ⟨inBasis,inBasis'⟩
    · cases pick
  · intro ⟨sourceIn,targetIn⟩
    refine List.mem_flatMap.mpr ⟨p.source,sourceIn,List.mem_filterMap.mpr ⟨p.target,targetIn,?_⟩⟩
    have valid : p.target.1 = p.source.1 + 1 ∧ p.source.2 + 2 ≤ p.target.2 :=
      ⟨p.adjacent,p.quantumRise⟩
    simp [valid]

private theorem mem_edges {basis : BigradedBasis} {source target : Int} :
    (source,target) ∈ (eligiblePairs basis).map pairEdge ↔ pairingEdge basis source target := by
  simp only [List.mem_map,mem_eligiblePairs,pairingEdge, and_assoc]

/-- Consume an edge once its source has been reached. The list can retain
duplicate vertices, while the pending edge count decreases at each step. -/
private def explore (pending : List (Int × Int)) (seen : List Int) : List Int :=
  match _found : pending.find? (fun edge => seen.contains edge.1) with
  | none => seen
  | some edge => explore (pending.erase edge) (edge.2 :: seen)
termination_by pending.length
decreasing_by
  have member := List.mem_of_find?_eq_some _found
  have length := List.length_erase_of_mem member
  have nonempty := List.length_pos_of_mem member
  omega

private theorem explore_closed (pending : List (Int × Int)) (seen : List Int) :
    seen ⊆ explore pending seen ∧
    ∀ edge ∈ pending, edge.1 ∈ explore pending seen → edge.2 ∈ explore pending seen := by
  fun_induction explore with
  | case1 pending seen absent =>
    exact ⟨fun _ h => h, fun edge member start =>
      ((List.find?_eq_none.mp absent) edge member (List.contains_iff_mem.mpr start)).elim⟩
  | case2 pending seen edge found ih =>
    refine ⟨fun _ h => ih.1 (List.mem_cons_of_mem _ h), fun next member start => ?_⟩
    by_cases same : next = edge
    · subst next
      exact ih.1 List.mem_cons_self
    · exact ih.2 next ((List.mem_erase_of_ne same).mpr member) start

private theorem explore_sound {basis : BigradedBasis} {start : Int}
    (pending : List (Int × Int)) (seen : List Int)
    (edges : ∀ edge ∈ pending, pairingEdge basis edge.1 edge.2)
    (reachable : ∀ vertex ∈ seen, PairingReachable basis start vertex) :
    ∀ vertex ∈ explore pending seen, PairingReachable basis start vertex := by
  fun_induction explore with
  | case1 pending seen absent =>
    exact reachable
  | case2 pending seen edge found ih =>
    have edgeMem := List.mem_of_find?_eq_some found
    have reachedSource := List.contains_iff_mem.mp
      (List.find?_some (p := fun e : Int × Int => seen.contains e.1) found)
    refine ih (fun other h => edges other (List.mem_of_mem_erase h)) (fun vertex h => ?_)
    rcases List.mem_cons.mp h with rfl | inSeen
    · exact .step (reachable _ reachedSource) (edges _ edgeMem)
    · exact reachable _ inSeen

private theorem mem_explored_iff (basis : BigradedBasis) (start finish : Int) :
    finish ∈ explore ((eligiblePairs basis).map pairEdge) [start] ↔ PairingReachable basis start finish := by
  let pending := (eligiblePairs basis).map pairEdge
  constructor
  · exact explore_sound pending [start] (fun ⟨_,_⟩ h => mem_edges.mp h)
      (fun q h => by
        have eq : q = start := List.mem_singleton.mp h
        subst q
        exact .refl) finish
  · intro path
    obtain ⟨included,closed⟩ := explore_closed pending [start]
    induction path with
    | refl => exact included (by simp)
    | @step u v _ edge ih => exact closed (u,v) (mem_edges.mpr edge) ih

/-- Decide reachability in the graph of possible cancellation pairs. -/
def checkPairingReachable (basis : BigradedBasis) (start finish : Int) : Bool :=
  (explore ((eligiblePairs basis).map pairEdge) [start]).contains finish

theorem checkPairingReachable_eq_true_iff (basis : BigradedBasis) (start finish : Int) :
    checkPairingReachable basis start finish = true ↔ PairingReachable basis start finish :=
  List.contains_iff_mem.trans (mem_explored_iff basis start finish)

private def cyclePairs (basis : BigradedBasis) : List QuantumPair :=
  (eligiblePairs basis).filter fun p =>
    checkPairingReachable basis (pairEdge p).2 (pairEdge p).1

/-- Look for an ordinary generator other than the zero survivor that has
no possible incident edge on any directed cycle. -/
def checkBlockedPairingGrade (basis : BigradedBasis) : Bool :=
  let candidates := cyclePairs basis
  basis.any fun grade => grade != (0,0) && !(candidates.any fun p => p.degrees.contains grade)

theorem checkBlockedPairingGrade_eq_true_iff (basis : BigradedBasis) :
    checkBlockedPairingGrade basis = true ↔
      ∃ grade ∈ basis, grade ≠ (0,0) ∧ ∀ p : QuantumPair,
        p.source ∈ basis → p.target ∈ basis → grade ∈ p.degrees →
          ¬ PairingReachable basis (pairEdge p).2 (pairEdge p).1 := by
  simp only [checkBlockedPairingGrade,List.any_eq_true,Bool.and_eq_true,bne_iff_ne,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,not_exists,not_and,cyclePairs,List.mem_filter,
    mem_eligiblePairs,checkPairingReachable_eq_true_iff,List.contains_iff_mem]
  apply exists_congr
  intro grade
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro noIncident p sourceIn targetIn incident path
    exact noIncident p ⟨⟨sourceIn,targetIn⟩,path⟩ incident
  · rintro noCycle p ⟨⟨sourceIn,targetIn⟩,path⟩ incident
    exact noCycle p sourceIn targetIn incident path

theorem not_isUnknot_of_checkBlockedPairingGrade (b : Braid)
    (unit : jonesCoefficient b = oneCoefficient)
    (blocked : checkBlockedPairingGrade (homologyDegrees b) = true) : ¬ IsUnknot b := by
  intro trivial
  have knot := (isKnot_markov trivial).mpr unknot_isKnot
  obtain ⟨s,pairs,shape,filtration⟩ := homology_degree_pairing b knot
  have atZero := canonicalClassAbove_of_isUnknot trivial 0
  have aboveZero := canonicalClassAbove_of_isUnknot trivial 1
  have lower := (filtration 0).mp (atZero.mpr (Int.le_refl 0))
  have upper : ¬ 1 ≤ s := fun hs => by have h := aboveZero.mp ((filtration 1).mpr hs); omega
  have zero : s = 0 := by omega
  subst s
  obtain ⟨grade,inBasis,different,noCycle⟩ := (checkBlockedPairingGrade_eq_true_iff _).mp blocked
  have paired : grade ∈ pairs.flatMap QuantumPair.degrees :=
    (List.mem_cons.mp (shape.mem_iff.mp inBasis)).resolve_left different
  obtain ⟨p,inPairs,inDegrees⟩ := List.mem_flatMap.mp paired
  have member {g : Int × Int} (hg : g ∈ p.degrees) : g ∈ homologyDegrees b :=
    shape.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,inPairs,hg⟩))
  exact noCycle p (member (by simp [QuantumPair.degrees])) (member (by simp [QuantumPair.degrees]))
    inDegrees (return_path_of_zero_survivor b unit shape p inPairs)

/-- Test the exact challenge hypotheses and the blocked-degree condition. -/
def checkJonesCounterexampleByBlockedGrade (b : Braid) : Bool :=
  ClosurePermutation.cycleCount (b.word.map Crossing.index) == 1 &&
    CoefficientSupport.checkUnitJones b && checkBlockedPairingGrade (homologyDegrees b)

theorem exists_counterexample_of_checkBlockedGrade {b : Braid}
    (accepted : checkJonesCounterexampleByBlockedGrade b = true) :
    ∃ c : Braid, IsKnot c ∧ jonesCoefficient c = oneCoefficient ∧ ¬ IsUnknot c := by
  simp only [checkJonesCounterexampleByBlockedGrade, Bool.and_eq_true, beq_iff_eq,
    CoefficientSupport.checkUnitJones_eq_true_iff] at accepted
  obtain ⟨⟨components,unit⟩,blocked⟩ := accepted
  have knot : IsKnot b := by
    rw [IsKnot,ClosurePermutation.componentCount_eq_cycleCount b.word]
    exact components
  exact ⟨b,knot,unit,not_isUnknot_of_checkBlockedPairingGrade b unit blocked⟩

end Jones.Khovanov.Reduction
