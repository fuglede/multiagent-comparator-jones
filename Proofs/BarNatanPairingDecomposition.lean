import Proofs.BarNatanPairingPaths

/-!
# Path and cycle decomposition of the signed Bar–Natan pairs

The weighted balance yields a walk from degree zero to the canonical
degree using at most one copy of any particular pair. Removing its
occurrences leaves a balanced list. Each subsequent extraction removes
a nonempty closed walk, so the procedure accounts for all multiplicities.
-/

namespace Jones.Khovanov.Reduction

open Pivot

/-- An ordered list of directed pairs with matching successive
quantum endpoints. -/
inductive PairWalk : Int → List QuantumPair → Int → Prop where
  | nil (q : Int) : PairWalk q [] q
  | cons (p : QuantumPair) {rest : List QuantumPair} {q : Int}
      (tail : PairWalk p.endQuantum rest q) : PairWalk p.startQuantum (p :: rest) q

namespace PairWalk

theorem nil_iff {a b : Int} : PairWalk a [] b ↔ a = b := by
  constructor
  · intro walk
    cases walk
    rfl
  · rintro rfl
    exact .nil a

theorem cons_iff {a b : Int} {p : QuantumPair} {xs : List QuantumPair} :
    PairWalk a (p :: xs) b ↔ a = p.startQuantum ∧ PairWalk p.endQuantum xs b := by
  constructor
  · intro walk
    cases walk with
    | cons _ rest => exact ⟨rfl, rest⟩
  · rintro ⟨rfl, rest⟩
    exact .cons p rest

theorem append {a b c : Int} {xs ys : List QuantumPair}
    (first : PairWalk a xs b) (second : PairWalk b ys c) : PairWalk a (xs ++ ys) c := by
  induction first with
  | nil => exact second
  | cons e _ ih => exact .cons e (ih second)

theorem snoc (p : QuantumPair) {a : Int} {xs : List QuantumPair}
    (walk : PairWalk a xs p.startQuantum) : PairWalk a (xs ++ [p]) p.endQuantum :=
  walk.append (.cons p (.nil _))

theorem prefix_through {a b : Int} {xs : List QuantumPair} (walk : PairWalk a xs b)
    {p : QuantumPair} (member : p ∈ xs) :
    ∃ part : List QuantumPair, PairWalk a part p.endQuantum ∧ part.Sublist xs := by
  induction walk with
  | nil => exact (List.not_mem_nil member).elim
  | @cons e rest q tail ih =>
    rcases List.mem_cons.mp member with same | inRest
    · subst p
      exact ⟨[e], .cons e (.nil _), List.Sublist.cons_cons e (List.nil_sublist rest)⟩
    · obtain ⟨part, subwalk, sublist⟩ := ih inRest
      exact ⟨e :: part, .cons e subwalk, List.Sublist.cons_cons e sublist⟩

theorem weighted_sum {a b : Int} {xs : List QuantumPair} (walk : PairWalk a xs b) (w : Int → Int) :
    (xs.map fun p => p.weightedContribution w).sum = w a - w b := by
  induction walk with
  | nil => simp
  | cons p tail ih => simp only [List.map_cons, List.sum_cons, p.weightedContribution_oriented, ih]; omega

end PairWalk

private theorem walk_of_reach {pairs : List QuantumPair} {a b : Int} (reach : PairReach pairs a b) :
    ∃ trail : List QuantumPair, PairWalk a trail b ∧ trail.Nodup ∧ trail ⊆ pairs := by
  classical
  induction reach with
  | refl => exact ⟨[], .nil _, by simp, fun _ h => (List.not_mem_nil h).elim⟩
  | @step p hp _ ih =>
    obtain ⟨trail, walk, nd, subset⟩ := ih
    by_cases earlier : p ∈ trail
    · obtain ⟨part, subwalk, sublist⟩ := walk.prefix_through earlier
      exact ⟨part, subwalk, sublist.nodup nd, fun _ hx => subset (sublist.subset hx)⟩
    · refine ⟨trail ++ [p], walk.snoc p, List.nodup_append.mpr ⟨nd, by simp, ?_⟩, ?_⟩
      · intro x hx y hy eq
        have same := List.mem_singleton.mp hy
        exact earlier ((eq.trans same) ▸ hx)
      · intro x hx
        rcases List.mem_append.mp hx with before | last
        · exact subset before
        · exact (List.mem_singleton.mp last).symm ▸ hp

private theorem perm_append_of_nodup_subset [DecidableEq α] (xs ys : List α) (nd : xs.Nodup)
    (subset : xs ⊆ ys) : ∃ rest, ys.Perm (xs ++ rest) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, .refl _⟩
  | cons x xs ih =>
    obtain ⟨absent, tailNodup⟩ := List.nodup_cons.mp nd
    have tailSubset : xs ⊆ ys.erase x := by
      intro a ha
      have ne : a ≠ x := fun eq => absent (eq ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (subset (List.mem_cons_of_mem _ ha))
    obtain ⟨rest, perm⟩ := ih (ys.erase x) tailNodup tailSubset
    exact ⟨rest, (List.perm_cons_erase (subset List.mem_cons_self)).trans (perm.cons x)⟩

private theorem pairSum_perm {xs ys : List QuantumPair} (perm : xs.Perm ys) (w : Int → Int) :
    (xs.map fun p => p.weightedContribution w).sum = (ys.map fun p => p.weightedContribution w).sum := by
  simp only [List.sum_eq_foldr]
  exact (perm.map _).foldr_eq' (fun x _ y _ z => by omega) 0

/-- A weighted balance with one source and one sink decomposes into
a trail and a remaining list with zero balance. -/
theorem extract_pair_trail (pairs : List QuantumPair) (a b : Int)
    (balance : ∀ w : Int → Int, (pairs.map fun p => p.weightedContribution w).sum = w a - w b) :
    ∃ trail rest : List QuantumPair, pairs.Perm (trail ++ rest) ∧ PairWalk a trail b ∧ trail.Nodup ∧
      ∀ w : Int → Int, (rest.map fun p => p.weightedContribution w).sum = 0 := by
  classical
  have reach := PairReach.of_weighted_balance pairs a b balance
  obtain ⟨trail, walk, nodup, subset⟩ := walk_of_reach reach
  obtain ⟨rest, perm⟩ := perm_append_of_nodup_subset trail pairs nodup subset
  refine ⟨trail, rest, perm, walk, nodup, fun w => ?_⟩
  have eq := (pairSum_perm perm w).symm.trans (balance w)
  rw [List.map_append, List.sum_append_int, walk.weighted_sum w] at eq
  omega

private theorem decompose_within (fuel : Nat) (pairs : List QuantumPair) (bound : pairs.length ≤ fuel)
    (balance : ∀ w : Int → Int, (pairs.map fun p => p.weightedContribution w).sum = 0) :
    ∃ closed : List (List QuantumPair), pairs.Perm closed.flatten ∧
      ∀ walk ∈ closed, walk ≠ [] ∧ ∃ q, PairWalk q walk q := by
  induction fuel generalizing pairs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.le_zero.mp bound)
    subst pairs
    exact ⟨[], .refl _, fun _ h => (List.not_mem_nil h).elim⟩
  | succ fuel ih =>
    cases pairs with
    | nil => exact ⟨[], .refl _, fun _ h => (List.not_mem_nil h).elim⟩
    | cons p pairs =>
      have residual (w : Int → Int) : (pairs.map fun e => e.weightedContribution w).sum =
          w p.endQuantum - w p.startQuantum := by
        have eq := balance w
        simp only [List.map_cons, List.sum_cons, p.weightedContribution_oriented] at eq
        omega
      obtain ⟨trail, rest, perm, walk, _, balancedRest⟩ := extract_pair_trail pairs p.endQuantum p.startQuantum residual
      have shorter : rest.length ≤ fuel := by
        have len := perm.length_eq
        simp only [List.length_append, List.length_cons] at len bound
        omega
      obtain ⟨cycles, sortedRest, areClosed⟩ := ih rest shorter balancedRest
      refine ⟨(p :: trail) :: cycles, ?_, ?_⟩
      · change (p :: pairs).Perm ((p :: trail) ++ cycles.flatten)
        exact (perm.cons p).trans ((sortedRest.append_left trail).cons p)
      · intro xs member
        rcases List.mem_cons.mp member with rfl | inRest
        · exact ⟨by simp, p.startQuantum, .cons p walk⟩
        · exact areClosed xs inRest

/-- A list with zero weighted balance is a disjoint list of nonempty
closed walks, as an equality of edge multisets. -/
theorem decompose_balanced_pairs (pairs : List QuantumPair)
    (balance : ∀ w : Int → Int, (pairs.map fun p => p.weightedContribution w).sum = 0) :
    ∃ closed : List (List QuantumPair), pairs.Perm closed.flatten ∧
      ∀ walk ∈ closed, walk ≠ [] ∧ ∃ q, PairWalk q walk q :=
  decompose_within pairs.length pairs (Nat.le_refl _) balance

/-- A unit-Jones degree pairing consists of a directed trail from
zero to the survivor's quantum degree and nonempty closed walks. -/
theorem unitJones_pairing_decomposition (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees)) :
    ∃ trail : List QuantumPair, ∃ closed : List (List QuantumPair),
      pairs.Perm (trail ++ closed.flatten) ∧ PairWalk 0 trail survivor ∧ trail.Nodup ∧
      ∀ walk ∈ closed, walk ≠ [] ∧ ∃ q, PairWalk q walk q := by
  have balance := unitJones_pairing_weighted_balance b unit shape
  obtain ⟨trail, rest, perm, walk, nodup, balancedRest⟩ :=
    extract_pair_trail pairs 0 survivor balance
  obtain ⟨closed, cycles, areClosed⟩ := decompose_balanced_pairs rest balancedRest
  exact ⟨trail, closed, perm.trans (cycles.append_left trail), walk, nodup, areClosed⟩

/-- The canonical knot pairing gives the trail and closed walks on the
entire ordinary degree table, including multiplicities. -/
theorem unitJones_canonical_pairing_decomposition (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ (survivor : Int) (trail : List QuantumPair) (closed : List (List QuantumPair)),
      (∀ cutoff, canonicalClassAbove b cutoff ↔ cutoff ≤ survivor) ∧
      (homologyDegrees b).Perm ((0,survivor) :: (trail ++ closed.flatten).flatMap QuantumPair.degrees) ∧
      PairWalk 0 trail survivor ∧ trail.Nodup ∧
      ∀ walk ∈ closed, walk ≠ [] ∧ ∃ q, PairWalk q walk q := by
  obtain ⟨survivor,pairs,shape,filtration⟩ := homology_degree_pairing b knot
  obtain ⟨trail,closed,perm,walk,nodup,areClosed⟩ := unitJones_pairing_decomposition b unit shape
  exact ⟨survivor,trail,closed,filtration,
    shape.trans ((perm.flatMap_right QuantumPair.degrees).cons (0,survivor)),walk,nodup,areClosed⟩

#print axioms extract_pair_trail
#print axioms decompose_balanced_pairs
#print axioms unitJones_canonical_pairing_decomposition

end Jones.Khovanov.Reduction
