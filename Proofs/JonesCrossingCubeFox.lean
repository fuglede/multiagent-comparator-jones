import Proofs.JonesCrossingCube
import Proofs.FoxColoringObstruction

/-!
# Fox coloring obstructions to reconnection

Propagate colors through the fully smoothed braid and record the
difference of the two colors at each variable crossing. If all of
these differences vanish, every reinsertion preserves the coloring.
A unit-Jones knot corner therefore determines every fixed coloring
of the smoothing from one initial color and the recorded differences.
-/

namespace Jones.CrossingCube

open Lean.Grind TemperleyLiebZero.Tensor

variable {K : Type} [CommRing K]

/-- The incident Fox color differences at the variable crossings,
computed using the fully smoothed word. -/
def foxSlotDifferences : Pattern n → (Nat → K) → List K
  | [], _ => []
  | .fixed c :: rest, v => foxSlotDifferences rest (foxCrossing c.sign.flip c.index.val v)
  | .switchable i :: rest, v => (v i.val - v (i.val+1)) :: foxSlotDifferences rest v

/-- One initial color together with the differences at all reconnections. -/
def foxSmoothingSignature (pattern : Pattern n) (v : Nat → K) : List K :=
  v 0 :: foxSlotDifferences pattern v

@[simp] theorem foxSlotDifferences_length (pattern : Pattern n) (v : Nat → K) :
    (foxSlotDifferences pattern v).length = variableCount pattern := by
  induction pattern generalizing v with
  | nil => rfl
  | cons entry rest ih => cases entry <;> simp only [foxSlotDifferences, variableCount, List.length_cons, ih]

@[simp] theorem foxSmoothingSignature_length (pattern : Pattern n) (v : Nat → K) :
    (foxSmoothingSignature pattern v).length = variableCount pattern + 1 := by
  simp only [foxSmoothingSignature, List.length_cons, foxSlotDifferences_length]

private theorem foxCrossing_eq_self_of_equal (s : Sign) (i : Nat) (v : Nat → K) (same : v i = v (i+1)) :
    foxCrossing s i v = v := by
  funext j
  rw [foxCrossing, same]
  split <;> grind only

/-- Inserting crossings between equally colored strands leaves Fox propagation unchanged. -/
theorem foxColorWord_eq_smoothed (pattern : Pattern n) {w : BraidWord n} (member : w ∈ signings pattern)
    (v : Nat → K) (zero : ∀ d ∈ foxSlotDifferences pattern v, d = 0) :
    foxColorWord w v = foxColorWord (smoothAll pattern) v := by
  induction pattern generalizing w v with
  | nil =>
    have empty : w = [] := List.mem_singleton.mp member
    subst w
    rfl
  | cons entry rest ih =>
    cases entry with
    | fixed c =>
      obtain ⟨tail,tailMem,rfl⟩ := List.mem_map.mp member
      exact ih tailMem _ zero
    | switchable i =>
      obtain ⟨s,tail,tailMem,rfl⟩ := exists_signed_cons_of_mem member
      have diff : v i.val - v (i.val+1) = 0 := zero _ (List.mem_cons_self ..)
      have same : v i.val = v (i.val+1) := by grind only
      change foxColorWord tail (foxCrossing s.flip i.val v) = foxColorWord (smoothAll rest) v
      rw [foxCrossing_eq_self_of_equal s.flip i.val v same]
      exact ih tailMem v (fun d present => zero d (List.mem_cons_of_mem _ present))

/-- One nonconstant fixed coloring of the smoothing, matching at every
inserted crossing, excludes unit Jones for every knot corner. -/
theorem not_unit_of_matching_foxColoring (pattern : Pattern n) {w : BraidWord n} (member : w ∈ signings pattern)
    (knot : IsKnot ⟨n,w⟩) (v : Nat → K)
    (fixed : ∀ j < n+1, foxColorWord (smoothAll pattern) v j = v j)
    (zero : ∀ d ∈ foxSlotDifferences pattern v, d = 0)
    (j : Nat) (inside : j < n+1) (different : v j ≠ v 0) :
    jonesCoefficient ⟨n,w⟩ ≠ oneCoefficient := by
  have same := foxColorWord_eq_smoothed pattern member v zero
  exact not_unitJones_of_nonconstant_foxColoring knot v (fun k bound => by rw [same, fixed k bound])
    j inside different

private theorem foxCrossing_sub (s : Sign) (i : Nat) (v u : Nat → K) :
    foxCrossing s i (fun j => v j - u j) = fun j => foxCrossing s i v j - foxCrossing s i u j := by
  funext j
  unfold foxCrossing
  split <;> grind only

private theorem foxColorWord_sub (w : BraidWord n) (v u : Nat → K) :
    foxColorWord w (fun j => v j - u j) = fun j => foxColorWord w v j - foxColorWord w u j := by
  induction w generalizing v u with
  | nil => rfl
  | cons c tail ih =>
    change foxColorWord tail (foxCrossing c.sign.flip c.index.val (fun j => v j - u j)) =
      fun j => foxColorWord tail (foxCrossing c.sign.flip c.index.val v) j -
        foxColorWord tail (foxCrossing c.sign.flip c.index.val u) j
    rw [foxCrossing_sub, ih]

private theorem foxSlotDifferences_sub (pattern : Pattern n) (v u : Nat → K) :
    foxSlotDifferences pattern (fun j => v j - u j) =
      List.zipWith (· - ·) (foxSlotDifferences pattern v) (foxSlotDifferences pattern u) := by
  induction pattern generalizing v u with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | fixed c => simp only [foxSlotDifferences, foxCrossing_sub, ih]
    | switchable i =>
      simp only [foxSlotDifferences, List.zipWith_cons_cons, ih, List.cons.injEq, and_true]
      grind only

private theorem zipWith_sub_self (xs : List K) : ∀ d ∈ List.zipWith (· - ·) xs xs, d = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro d member
    rcases List.mem_cons.mp member with rfl | rest
    · grind only
    · exact ih d rest

/-- For a unit-Jones knot corner, two fixed Fox colorings of the
smoothing with the same signature agree on every strand. -/
theorem foxSmoothingSignature_injective (pattern : Pattern n) {w : BraidWord n} (member : w ∈ signings pattern)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) {v u : Nat → K}
    (vFixed : ∀ j < n+1, foxColorWord (smoothAll pattern) v j = v j)
    (uFixed : ∀ j < n+1, foxColorWord (smoothAll pattern) u j = u j)
    (same : foxSmoothingSignature pattern v = foxSmoothingSignature pattern u) :
    ∀ j < n+1, v j = u j := by
  have ⟨base,slots⟩ := List.cons.inj same
  let diff (j : Nat) := v j - u j
  have fixed (j : Nat) (bound : j < n+1) : foxColorWord (smoothAll pattern) diff j = diff j := by
    simp only [diff, foxColorWord_sub, vFixed j bound, uFixed j bound]
  have zero : ∀ d ∈ foxSlotDifferences pattern diff, d = 0 := by
    unfold diff
    rw [foxSlotDifferences_sub, slots]
    exact zipWith_sub_self _
  intro j inside
  have constant := foxColorWord_constant_of_unitJones knot unit diff
    (fun k bound => by rw [foxColorWord_eq_smoothed pattern member diff zero, fixed k bound]) j inside
  change v j - u j = v 0 - u 0 at constant
  grind only

private def signaturesOfLength (p : Nat) : Nat → List (List (Fin p))
  | 0 => [[]]
  | k+1 => (List.finRange p).flatMap fun a => (signaturesOfLength p k).map (a :: ·)

private theorem mem_signaturesOfLength {p k : Nat} {xs : List (Fin p)} (size : xs.length = k) :
    xs ∈ signaturesOfLength p k := by
  induction k generalizing xs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp size
    subst xs
    exact List.mem_cons_self ..
  | succ k ih =>
    cases xs with
    | nil => simp at size
    | cons a xs =>
      have tail : xs.length = k := by simpa only [List.length_cons, Nat.succ.injEq] using size
      exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_map_of_mem (ih tail)⟩

private theorem signaturesOfLength_count (p k : Nat) : (signaturesOfLength p k).length = p^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signaturesOfLength, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate_nat, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

/-- If a corner is a unit-Jones knot, the fully smoothed braid has at
most `p^(k+1)` distinct fixed colorings over `Fin p` on its strands,
where `k` is the number of inserted crossings. -/
theorem foxColoring_count_le {p : Nat} [CommRing (Fin p)] (pattern : Pattern n) {w : BraidWord n}
    (member : w ∈ signings pattern) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) (colorings : List (Nat → Fin p))
    (distinct : colorings.Pairwise fun v u => ∃ j < n+1, v j ≠ u j)
    (fixed : ∀ v ∈ colorings, ∀ j < n+1, foxColorWord (smoothAll pattern) v j = v j) :
    colorings.length ≤ p^(variableCount pattern+1) := by
  let signatures := colorings.map (foxSmoothingSignature pattern)
  have nodup : signatures.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply distinct.imp_of_mem
    intro v u hv hu apart same
    obtain ⟨j,inside,different⟩ := apart
    exact different (foxSmoothingSignature_injective pattern member knot unit (fixed v hv) (fixed u hu) same j inside)
  have subset : signatures ⊆ signaturesOfLength p (variableCount pattern+1) := by
    intro xs present
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp present
    exact mem_signaturesOfLength (foxSmoothingSignature_length pattern v)
  simpa only [signatures, List.length_map, signaturesOfLength_count] using nodup.length_le_of_subset subset

end Jones.CrossingCube
