import Proofs.TwoPassCircles
import Proofs.ResolutionThreeRoutings

/-!
# Weighted closure identities for adding the last gap

Weights and the loop factor are rational parameters. The formulas
are linear in the two families of states, and use only whether
the newest two smoothings are vertical or cap-and-cup.
-/

namespace Jones.TwoPassTrace

open StabilizationSmoothing

abbrev WeightedRows (n : Nat) := Rows n × Rat

/-- Add a weighted smoothing at the new last gap. -/
def extendState (flag : Bool) (scalar : Rat) (state : WeightedRows n) : WeightedRows (n+1) :=
  (extendRows state.1 flag, state.2 * scalar)

/-- Add the smoothing to every state in one pass. -/
def extendStates (flag : Bool) (scalar : Rat) (states : List (WeightedRows n)) : List (WeightedRows (n+1)) :=
  states.map (extendState flag scalar)

private def stateWeight (loop : Rat) (l r : WeightedRows n) : Rat :=
  l.2 * r.2 * loop ^ (componentCount (l.1 ++ r.1) - 1)

private def pairSum (l : List α) (r : List β) (f : α → β → Rat) : Rat :=
  (r.map (fun ry => (l.map (fun lx => f lx ry)).sum)).sum

/-- Sum the closure weights of a family of two-pass states. -/
def weightSum (loop : Rat) (l r : List (WeightedRows n)) : Rat :=
  pairSum l r (stateWeight loop)

/-- Two empty passes close to one circle and have normalized loop weight one. -/
theorem weightSum_empty (loop : Rat) : weightSum (n := 0) loop [([],1)] [([],1)] = 1 := by
  change 1*1*loop^(0 : Nat) + 0 + 0 = 1
  simp [Rat.add_zero]

private theorem list_sum_add (l : List α) (f g : α → Rat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [Rat.add_zero]
  | cons x tail ih => simp only [List.map_cons,List.sum_cons,ih]; grind

private theorem list_sum_scale (l : List α) (a : Rat) (f : α → Rat) :
    (l.map (fun x => a * f x)).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x tail ih => simp only [List.map_cons,List.sum_cons,ih,Rat.mul_add]

theorem weightSum_append_left (loop : Rat) (l₁ l₂ r : List (WeightedRows n)) :
    weightSum loop (l₁ ++ l₂) r = weightSum loop l₁ r + weightSum loop l₂ r := by
  simp only [weightSum,pairSum,List.map_append,List.sum_append,list_sum_add]

theorem weightSum_append_right (loop : Rat) (l r₁ r₂ : List (WeightedRows n)) :
    weightSum loop l (r₁ ++ r₂) = weightSum loop l r₁ + weightSum loop l r₂ := by
  simp only [weightSum,pairSum,List.map_append,List.sum_append]

private theorem pairSum_scale (l : List α) (r : List β) (a : Rat) (f : α → β → Rat) :
    pairSum l r (fun x y => a * f x y) = a * pairSum l r f := by
  simp only [pairSum,list_sum_scale]

private theorem stateWeight_at_most_one (loop : Rat) (l r : WeightedRows n) (p q : Rat)
    (a b : Bool) (one : a = false ∨ b = false) :
    stateWeight loop (extendState a p l) (extendState b q r) =
      (p*q*(if a || b then 1 else loop)) * stateWeight loop l r := by
  simp only [stateWeight,extendState,right_gap_at_most_one l.1 r.1 a b one]
  cases a <;> cases b <;> simp at one ⊢
  · have positive := ResolutionThreeRoutings.componentCount_positive (l.1 ++ r.1)
    have power : loop ^ componentCount (l.1 ++ r.1) =
        loop ^ (componentCount (l.1 ++ r.1) - 1) * loop := by
      rw [← Rat.pow_succ]
      exact congrArg (fun k : Nat => loop ^ k) (by omega)
    rw [power]
    grind
  · grind
  · grind

/-- At most one new cap gives a fixed scalar times the smaller trace. -/
theorem weightSum_at_most_one (loop : Rat) (l r : List (WeightedRows n)) (p q : Rat)
    (a b : Bool) (one : a = false ∨ b = false) :
    weightSum loop (extendStates a p l) (extendStates b q r) =
      (p*q*(if a || b then 1 else loop)) * weightSum loop l r := by
  have point : (fun (x y : WeightedRows n) => stateWeight loop (extendState a p x) (extendState b q y)) =
      (fun x y => (p*q*(if a || b then 1 else loop)) * stateWeight loop x y) := by
    funext x y
    exact stateWeight_at_most_one loop x y p q a b one
  change pairSum (l.map _) (r.map _) (stateWeight loop) = _
  rw [show pairSum (l.map (extendState a p)) (r.map (extendState b q)) (stateWeight loop) =
    pairSum l r (fun x y => stateWeight loop (extendState a p x) (extendState b q y)) by
      simp only [pairSum,List.map_map,Function.comp_def], point, pairSum_scale]
  rfl

private theorem stateWeight_two_caps (loop : Rat) (l : WeightedRows (n+1)) (r : WeightedRows n)
    (p q t : Rat) (inner : Bool) :
    stateWeight loop (extendState true p l) (extendState true q (extendState inner t r)) =
      (p*q*t*(if inner then 1 else loop)) * stateWeight loop l (extendState false 1 r) := by
  simp only [stateWeight,extendState,right_gap_two_caps l.1 r.1 inner,extend_vertical_count,Rat.mul_one]
  cases inner <;> simp
  · have positive := ResolutionThreeRoutings.componentCount_positive (l.1 ++ r.1.map widenRow)
    have power : loop ^ componentCount (l.1 ++ r.1.map widenRow) =
        loop ^ (componentCount (l.1 ++ r.1.map widenRow) - 1) * loop := by
      rw [← Rat.pow_succ]
      exact congrArg (fun k : Nat => loop ^ k) (by omega)
    rw [power]
    grind
  · grind

/-- When both new rows are caps, the next row of the second pass
becomes vertical. Its original weight is retained as a scalar. -/
theorem weightSum_two_caps (loop : Rat) (l : List (WeightedRows (n+1))) (r : List (WeightedRows n))
    (p q t : Rat) (inner : Bool) :
    weightSum loop (extendStates true p l) (extendStates true q (extendStates inner t r)) =
      (p*q*t*(if inner then 1 else loop)) * weightSum loop l (extendStates false 1 r) := by
  have point : (fun (x : WeightedRows (n+1)) (y : WeightedRows n) => stateWeight loop (extendState true p x)
      (extendState true q (extendState inner t y))) =
      (fun x y => (p*q*t*(if inner then 1 else loop)) * stateWeight loop x (extendState false 1 y)) := by
    funext x y
    exact stateWeight_two_caps loop x y p q t inner
  rw [show weightSum loop (extendStates true p l) (extendStates true q (extendStates inner t r)) =
      pairSum l r (fun x y => stateWeight loop (extendState true p x)
        (extendState true q (extendState inner t y))) by
    simp only [extendStates,weightSum,pairSum,List.map_map,Function.comp_def],point,pairSum_scale]
  simp only [extendStates,weightSum,pairSum,List.map_map,Function.comp_def]

/-- At a single gap, two caps produce the same loop factor as two
vertical rows. -/
theorem weightSum_two_caps_base (loop p q : Rat) :
    weightSum loop (extendStates (n := 0) true p [([],1)]) (extendStates true q [([],1)]) = p*q*loop := by
  change 1*p * (1*q) * loop ^ (componentCount (extendRows ([] : Rows 0) true ++ extendRows [] true) - 1) + 0 + 0 = _
  rw [right_gap_two_caps_base]
  simp [Rat.add_zero]

end Jones.TwoPassTrace
