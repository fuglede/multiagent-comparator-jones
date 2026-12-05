import Proofs.OuterResolution
import Proofs.KhovanovEuler

/-!
# Jones coefficients at a singleton outer crossing

The vertical and cap-and-cup terms at the unique outer crossing
combine to one signed writhe factor. This is canceled by the
normalization in the defining Jones coefficient function.
-/

namespace Jones.OuterJonesCoefficients

open OuterResolution ResolutionComponents Khovanov

/-- Add an unused strand on the chosen side of a crossing. -/
def liftCrossing (side : Side) (c : Crossing n) : Crossing (n+1) :=
  ⟨liftIndex side c.index, c.sign⟩

/-- Place the unique outer crossing between the lifted prefix and suffix. -/
def insertOuterWord (side : Side) (u v : BraidWord n) (s : Sign) : BraidWord (n+1) :=
  u.map (liftCrossing side) ++ ⟨outerIndex side n, s⟩ :: v.map (liftCrossing side)

private def stateSum (word : BraidWord n) (f : Rows n → Int → Int) : Int :=
  ((bracketStates word).map fun (rs, exponent) => f rs exponent).sum

private theorem sum_map_add (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem stateSum_add (word : BraidWord n) (f g : Rows n → Int → Int) :
    stateSum word (fun rs a => f rs a + g rs a) = stateSum word f + stateSum word g :=
  sum_map_add (bracketStates word) (fun st => f st.1 st.2) (fun st => g st.1 st.2)

private theorem stateSum_neg (word : BraidWord n) (f : Rows n → Int → Int) :
    stateSum word (fun rs a => -f rs a) = -stateSum word f := by
  unfold stateSum
  generalize bracketStates word = states
  induction states with
  | nil => rfl
  | cons st tail ih =>
    obtain ⟨rs, a⟩ := st
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem stateSum_cons (c : Crossing n) (word : BraidWord n)
    (f : Rows n → Int → Int) :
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

private theorem stateSum_append (u v : BraidWord n) (f : Rows n → Int → Int) :
    stateSum (u ++ v) f =
      stateSum u (fun rs a => stateSum v (fun ss b => f (rs ++ ss) (a + b))) := by
  induction u generalizing f with
  | nil => simp [stateSum, bracketStates]
  | cons c tail ih =>
    simp only [List.cons_append, stateSum_cons, ih, Int.sub_eq_add_neg, Int.add_right_comm]

private theorem stateSum_lift (side : Side) (word : BraidWord n) (f : Rows (n+1) → Int → Int) :
    stateSum (word.map (liftCrossing side)) f =
      stateSum word (fun rs a => f (rs.map (liftRow side)) a) := by
  induction word generalizing f with
  | nil => rfl
  | cons c tail ih =>
    simp only [List.map_cons, stateSum_cons, ih]
    rfl

private theorem writhe_append (u v : BraidWord n) : writhe (u ++ v) = writhe u + writhe v := by
  simp [writhe, List.sum_append]

private theorem writhe_lift (side : Side) (w : BraidWord n) :
    writhe (w.map (liftCrossing side)) = writhe w := by
  simp only [writhe, List.map_map]
  rfl

private theorem writhe_insertOuter (side : Side) (u v : BraidWord n) (s : Sign) :
    writhe (insertOuterWord side u v s) = (writhe u + writhe v) + s.exponent := by
  unfold insertOuterWord
  rw [writhe_append, writhe_lift]
  change writhe u + (s.exponent + writhe (v.map (liftCrossing side))) = _
  rw [writhe_lift]
  omega

private theorem count_pos (rows : Rows n) : 0 < componentCount rows := by
  obtain ⟨c, hc, _⟩ := marked_vertex_unique_block rows
  rw [← closedComponents_length]
  exact List.length_pos_of_mem hc

private theorem outer_pair (side : Side) (u v : Rows n) (s : Sign) (a : Int) :
    loopPowerCoefficient (componentCount (insertOuter side u v false) - 1)
        (a + 3*s.exponent - s.exponent) +
      loopPowerCoefficient (componentCount (insertOuter side u v true) - 1)
        (a + 3*s.exponent + s.exponent) =
      -loopPowerCoefficient (componentCount (u ++ v) - 1) a := by
  have positive := count_pos (u ++ v)
  have size_false : componentCount (insertOuter side u v false) - 1 =
      (componentCount (u ++ v) - 1) + 1 := by
    rw [componentCount_insertOuter]
    simp
    omega
  have size_true : componentCount (insertOuter side u v true) - 1 =
      componentCount (u ++ v) - 1 := by simp [componentCount_insertOuter]
  rw [size_false, size_true]
  cases s
  · have av : a + 3 * Sign.positive.exponent - Sign.positive.exponent = a + 2 := by
      simp [Sign.exponent]
      omega
    have ac : a + 3 * Sign.positive.exponent + Sign.positive.exponent = a + 4 := by
      simp [Sign.exponent]
      omega
    rw [av, ac, loopPowerCoefficient, show a + 2 - 2 = a by omega,
      show a + 2 + 2 = a + 4 by omega]
    omega
  · have av : a + 3 * Sign.negative.exponent - Sign.negative.exponent = a - 2 := by
      simp [Sign.exponent]
      omega
    have ac : a + 3 * Sign.negative.exponent + Sign.negative.exponent = a - 4 := by
      simp [Sign.exponent]
      omega
    rw [av, ac, loopPowerCoefficient, show a - 2 - 2 = a - 4 by omega,
      show a - 2 + 2 = a by omega]
    omega

private theorem unnormalized_insertOuter (side : Side) (u v : BraidWord n) (s : Sign) (e : Int) :
    stateSum (insertOuterWord side u v s) (fun rs a =>
        loopPowerCoefficient (componentCount rs - 1)
          (e + 3 * ((writhe u + writhe v) + s.exponent) - a)) =
      -stateSum (u ++ v) (fun rs a =>
        loopPowerCoefficient (componentCount rs - 1) (e + 3 * (writhe u + writhe v) - a)) := by
  unfold insertOuterWord
  rw [stateSum_append, stateSum_lift, stateSum_append, ← stateSum_neg]
  apply congrArg (stateSum u)
  funext ru a
  rw [stateSum_cons, stateSum_lift, stateSum_lift, ← stateSum_add, ← stateSum_neg]
  apply congrArg (stateSum v)
  funext rv b
  let base := e + 3 * (writhe u + writhe v) - (a+b)
  have av : e + 3 * ((writhe u + writhe v) + s.exponent) - (a + (b + s.exponent)) =
      base + 3*s.exponent - s.exponent := by dsimp [base]; omega
  have ac : e + 3 * ((writhe u + writhe v) + s.exponent) - (a + (b - s.exponent)) =
      base + 3*s.exponent + s.exponent := by dsimp [base]; omega
  rw [av, ac]
  exact outer_pair side ru rv s base

private theorem paritySign_outer (w : Int) (s : Sign) :
    paritySign (w + s.exponent) = -paritySign w := by
  have mod : (w + s.exponent) % 2 = 1 - w % 2 := by cases s <;> simp [Sign.exponent] <;> omega
  unfold paritySign
  rw [mod]
  split <;> split <;> first | rfl | omega

/-- A signed singleton outer crossing can be erased, with its outer
strand, without changing any normalized Jones coefficient. -/
theorem jonesCoefficient_insertOuter (side : Side) (u v : BraidWord n) (s : Sign) :
    jonesCoefficient ⟨n+1, insertOuterWord side u v s⟩ = jonesCoefficient ⟨n, u ++ v⟩ := by
  funext e
  change paritySign (writhe (insertOuterWord side u v s)) *
      stateSum (insertOuterWord side u v s) (fun rs exp =>
        loopPowerCoefficient (componentCount rs - 1) (e + 3*writhe (insertOuterWord side u v s) - exp)) =
    paritySign (writhe (u ++ v)) * stateSum (u ++ v) (fun rs exp =>
      loopPowerCoefficient (componentCount rs - 1) (e + 3*writhe (u ++ v) - exp))
  rw [writhe_insertOuter, writhe_append, unnormalized_insertOuter, paritySign_outer, Int.neg_mul_neg]

end Jones.OuterJonesCoefficients
