import Statement

/-!
# Algebra of the defining bracket state sum

The order of the list of smoothing choices can be regrouped over a
concatenation before applying any diagram-specific weight.
-/

namespace Jones.BracketStateSum

/-- Sum a weight on smoothing states and their monomial exponents. -/
def stateSum (word : BraidWord n) (f : List (Fin n × Routing) → Int → Int) : Int :=
  ((bracketStates word).map fun (rs, exponent) => f rs exponent).sum

private theorem sum_map_add (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem stateSum_add (word : BraidWord n) (f g : List (Fin n × Routing) → Int → Int) :
    stateSum word (fun rs a => f rs a + g rs a) = stateSum word f + stateSum word g :=
  sum_map_add (bracketStates word) (fun st => f st.1 st.2) (fun st => g st.1 st.2)

theorem stateSum_cons (c : Crossing n) (word : BraidWord n)
    (f : List (Fin n × Routing) → Int → Int) :
    stateSum (c :: word) f =
      stateSum word (fun rs exp => f ((c.index, .vertical) :: rs) (exp + c.sign.exponent)) +
      stateSum word (fun rs exp => f ((c.index, .capCup) :: rs) (exp - c.sign.exponent)) := by
  unfold stateSum
  simp only [bracketStates]
  generalize bracketStates word = states
  induction states with
  | nil => rfl
  | cons st tail ih =>
    obtain ⟨rs, a⟩ := st
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons, ih]
    omega

theorem stateSum_append (u v : BraidWord n) (f : List (Fin n × Routing) → Int → Int) :
    stateSum (u ++ v) f =
      stateSum u (fun rs a => stateSum v (fun ss b => f (rs ++ ss) (a + b))) := by
  induction u generalizing f with
  | nil => simp [stateSum, bracketStates]
  | cons c tail ih =>
    simp only [List.cons_append, stateSum_cons, ih, Int.sub_eq_add_neg, Int.add_right_comm]

end Jones.BracketStateSum
