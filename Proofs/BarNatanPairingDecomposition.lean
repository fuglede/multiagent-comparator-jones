import Proofs.BarNatanPairingPaths

/-!
# Path and cycle decomposition of the signed Bar–Natan pairs

The weighted balance yields a walk from degree zero to the canonical
degree using at most one copy of any particular pair. Removing its
occurrences leaves a balanced list. Each subsequent extraction removes
a nonempty closed walk, so the procedure accounts for all multiplicities.
-/

namespace Jones.Khovanov.Reduction

open ConcreteCube Pivot

/-- An ordered list of directed pairs with matching successive
quantum endpoints. -/
inductive PairWalk : Int → List RisingPair → Int → Prop where
  | nil (q : Int) : PairWalk q [] q
  | cons (p : RisingPair) {rest : List RisingPair} {q : Int}
      (tail : PairWalk p.endQuantum rest q) : PairWalk p.startQuantum (p :: rest) q

namespace PairWalk

theorem nil_iff {a b : Int} : PairWalk a [] b ↔ a = b := by
  constructor
  · intro walk
    cases walk
    rfl
  · rintro rfl
    exact .nil a

theorem cons_iff {a b : Int} {p : RisingPair} {xs : List RisingPair} :
    PairWalk a (p :: xs) b ↔ a = p.startQuantum ∧ PairWalk p.endQuantum xs b := by
  constructor
  · intro walk
    cases walk with
    | cons _ rest => exact ⟨rfl, rest⟩
  · rintro ⟨rfl, rest⟩
    exact .cons p rest

theorem append {a b c : Int} {xs ys : List RisingPair}
    (first : PairWalk a xs b) (second : PairWalk b ys c) : PairWalk a (xs ++ ys) c := by
  induction first with
  | nil => exact second
  | cons e _ ih => exact .cons e (ih second)

theorem snoc (p : RisingPair) {a : Int} {xs : List RisingPair}
    (walk : PairWalk a xs p.startQuantum) : PairWalk a (xs ++ [p]) p.endQuantum :=
  walk.append (.cons p (.nil _))

theorem prefix_through {a b : Int} {xs : List RisingPair} (walk : PairWalk a xs b)
    {p : RisingPair} (member : p ∈ xs) :
    ∃ part : List RisingPair, PairWalk a part p.endQuantum ∧ part.Sublist xs := by
  induction walk with
  | nil => exact (List.not_mem_nil member).elim
  | @cons e rest q tail ih =>
    rcases List.mem_cons.mp member with same | inRest
    · subst p
      exact ⟨[e], .cons e (.nil _), List.Sublist.cons_cons e (List.nil_sublist rest)⟩
    · obtain ⟨part, subwalk, sublist⟩ := ih inRest
      exact ⟨e :: part, .cons e subwalk, List.Sublist.cons_cons e sublist⟩

theorem weighted_sum {a b : Int} {xs : List RisingPair} (walk : PairWalk a xs b) (w : Int → Int) :
    (xs.map fun p => p.weightedContribution w).sum = w a - w b := by
  induction walk with
  | nil => simp
  | cons p tail ih => simp only [List.map_cons, List.sum_cons, p.weightedContribution_oriented, ih]; omega

end PairWalk

private theorem walk_of_reach {pairs : List RisingPair} {a b : Int} (reach : PairReach pairs a b) :
    ∃ trail : List RisingPair, PairWalk a trail b ∧ trail.Nodup ∧ trail ⊆ pairs := by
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

private theorem pairSum_perm {xs ys : List RisingPair} (perm : xs.Perm ys) (w : Int → Int) :
    (xs.map fun p => p.weightedContribution w).sum = (ys.map fun p => p.weightedContribution w).sum := by
  simp only [List.sum_eq_foldr]
  exact (perm.map _).foldr_eq' (fun x _ y _ z => by omega) 0

/-- A weighted balance with one source and one sink decomposes into
a trail and a remaining list with zero balance. -/
theorem extract_pair_trail (pairs : List RisingPair) (a b : Int)
    (balance : ∀ w : Int → Int, (pairs.map fun p => p.weightedContribution w).sum = w a - w b) :
    ∃ trail rest : List RisingPair, pairs.Perm (trail ++ rest) ∧ PairWalk a trail b ∧ trail.Nodup ∧
      ∀ w : Int → Int, (rest.map fun p => p.weightedContribution w).sum = 0 := by
  classical
  have reach := PairReach.of_weighted_balance pairs a b balance
  obtain ⟨trail, walk, nodup, subset⟩ := walk_of_reach reach
  obtain ⟨rest, perm⟩ := perm_append_of_nodup_subset trail pairs nodup subset
  refine ⟨trail, rest, perm, walk, nodup, fun w => ?_⟩
  have eq := (pairSum_perm perm w).symm.trans (balance w)
  rw [List.map_append, List.sum_append_int, walk.weighted_sum w] at eq
  omega

private theorem decompose_within (fuel : Nat) (pairs : List RisingPair) (bound : pairs.length ≤ fuel)
    (balance : ∀ w : Int → Int, (pairs.map fun p => p.weightedContribution w).sum = 0) :
    ∃ closed : List (List RisingPair), pairs.Perm closed.flatten ∧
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
theorem decompose_balanced_pairs (pairs : List RisingPair)
    (balance : ∀ w : Int → Int, (pairs.map fun p => p.weightedContribution w).sum = 0) :
    ∃ closed : List (List RisingPair), pairs.Perm closed.flatten ∧
      ∀ walk ∈ closed, walk ≠ [] ∧ ∃ q, PairWalk q walk q :=
  decompose_within pairs.length pairs (Nat.le_refl _) balance

/-- The complete recorded pairing consists of a directed trail from
zero to the canonical degree and nonempty closed walks. -/
theorem unitJones_pairing_decomposition (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ q : Int, ∃ trail : List RisingPair, ∃ closed : List (List RisingPair),
      (∀ cutoff, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cutoff
        (BarNatanFiltered.classOfCoefficient b true) ↔ cutoff ≤ q) ∧
      (braidPairing b).pairs.Perm (trail ++ closed.flatten) ∧ PairWalk 0 trail q ∧ trail.Nodup ∧
      ∀ walk ∈ closed, walk ≠ [] ∧ ∃ q, PairWalk q walk q := by
  obtain ⟨survivor, _, filtered, balance⟩ := unitJones_pairing_weighted_balance b knot unit
  obtain ⟨trail, rest, perm, walk, nodup, balancedRest⟩ :=
    extract_pair_trail (braidPairing b).pairs 0 survivor.2 balance
  obtain ⟨closed, cycles, areClosed⟩ := decompose_balanced_pairs rest balancedRest
  exact ⟨survivor.2, trail, closed, filtered, perm.trans (cycles.append_left trail), walk, nodup, areClosed⟩

end Jones.Khovanov.Reduction
