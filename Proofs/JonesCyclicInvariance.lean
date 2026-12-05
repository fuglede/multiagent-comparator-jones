import Proofs.CircularSmoothingGraph

/-!
# Cyclic invariance of the exact Jones coefficients

Rotating the word preserves the smoothing count and the weight of
every state. The state order changes, so the proof regroups the
finite sums.
-/

namespace Jones

/-- States of a concatenation, ordered first by the state of the suffix. -/
theorem bracketStates_append (u v : BraidWord n) :
    bracketStates (u ++ v) = (bracketStates v).flatMap fun after =>
      (bracketStates u).map fun before => (before.1 ++ after.1, before.2 + after.2) := by
  induction u with
  | nil =>
    simp only [List.nil_append, bracketStates, List.map_cons, List.map_nil, Int.zero_add]
    simp
  | cons c u ih =>
    simp only [List.cons_append, bracketStates, ih, List.flatMap_assoc, List.map_flatMap, List.flatMap_map]
    congr 1
    funext after
    congr 1
    funext before
    obtain ⟨xs, a⟩ := before
    obtain ⟨ys, b⟩ := after
    simp only [List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and]
    constructor <;> (try simp only [and_true]) <;> omega

def bracketCoefficient (w : BraidWord n) (e : Int) : Int :=
  ((bracketStates w).map fun (rows, s) => loopPowerCoefficient (componentCount rows - 1) (e - s)).sum

private theorem sum_two_choices (xs : List α) (first second : α → β) (weight : β → Int) :
    ((xs.flatMap fun x => [first x, second x]).map weight).sum =
      (xs.map (weight ∘ first)).sum + (xs.map (weight ∘ second)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append, List.sum_cons,
      Function.comp_apply] at ih ⊢
    rw [ih]
    omega

theorem bracketCoefficient_cycle_single (c : Crossing n) (w : BraidWord n) (e : Int) :
    bracketCoefficient (c :: w) e = bracketCoefficient (w ++ [c]) e := by
  rw [bracketCoefficient, bracketCoefficient, bracketStates_append]
  simp only [bracketStates, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append,
    List.map_append, List.sum_append, List.map_map]
  rw [sum_two_choices]
  simp only [Function.comp_def, CircularSmoothingGraph.componentCount_cons_append, List.map_nil,
    List.sum_nil, Int.add_zero, Int.zero_add, Int.sub_eq_add_neg]

private theorem jonesCoefficient_cycle_single (c : Crossing n) (w : BraidWord n) :
    jonesCoefficient ⟨n, c :: w⟩ = jonesCoefficient ⟨n, w ++ [c]⟩ := by
  let s := c.sign.exponent
  let d := (w.map fun x => x.sign.exponent).sum
  funext e
  have writhe : ((w ++ [c]).map fun x => x.sign.exponent).sum = s + d := by
    simp [s, d, List.map_append, List.sum_append, Int.add_comm]
  change ((if (s + d) % 2 = 0 then 1 else -1) * bracketCoefficient (c :: w) (e + 3 * (s + d))) =
    ((if ((w ++ [c]).map fun x => x.sign.exponent).sum % 2 = 0 then 1 else -1) *
      bracketCoefficient (w ++ [c]) (e + 3 * ((w ++ [c]).map fun x => x.sign.exponent).sum))
  rw [writhe, bracketCoefficient_cycle_single]

/-- Every Jones coefficient is invariant under the cyclic Markov move. -/
theorem jonesCoefficient_cycle (u v : BraidWord n) :
    jonesCoefficient ⟨n, u ++ v⟩ = jonesCoefficient ⟨n, v ++ u⟩ := by
  induction u generalizing v with
  | nil => simp
  | cons c u ih =>
    rw [List.cons_append, jonesCoefficient_cycle_single, List.append_assoc, ih]
    simp [List.append_assoc]

end Jones
