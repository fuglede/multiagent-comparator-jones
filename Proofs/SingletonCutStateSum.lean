import Proofs.BracketStateSum
import Proofs.KhovanovEuler
import Proofs.SingletonCutCircles

/-!
# The state sum at a singleton cut

The two resolutions of the cut crossing combine to its writhe factor.
The remaining exponent of the loop factor is the sum of the two interval
exponents.
-/

namespace Jones.SingletonCut

open BracketStateSum ClosureRowEdges Khovanov ResolutionColumnInterval ResolutionComponents SmoothingOrientation

def liftCrossing (first : Nat) (fits : first + k ≤ n) (c : Crossing k) : Crossing n :=
  ⟨(liftRow first fits (c.index, .vertical)).1, c.sign⟩

/-- Two interval words with a single crossing at the common cut. -/
def word (s : Sign) (low : BraidWord left) (high : BraidWord right) : BraidWord (left + right + 1) :=
  ⟨seam left right, s⟩ :: (low.map (liftCrossing 0 (by omega)) ++ high.map (liftCrossing (left+1) (by omega)))

private theorem stateSum_lift (first : Nat) (fits : first + k ≤ n) (w : BraidWord k)
    (f : Rows n → Int → Int) :
    stateSum (w.map (liftCrossing first fits)) f =
      stateSum w (fun rs a => f (rs.map (liftRow first fits)) a) := by
  induction w generalizing f with
  | nil => rfl
  | cons c tail ih =>
    simp only [List.map_cons, stateSum_cons, ih]
    rfl

private theorem stateSum_congr (w : BraidWord n) {f g : Rows n → Int → Int}
    (eq : ∀ st ∈ bracketStates w, f st.1 st.2 = g st.1 st.2) : stateSum w f = stateSum w g := by
  unfold stateSum
  rw [List.map_congr_left eq]

private theorem stateSum_neg (w : BraidWord n) (f : Rows n → Int → Int) :
    stateSum w (fun rs a => -f rs a) = -stateSum w f := by
  unfold stateSum
  generalize bracketStates w = states
  induction states with
  | nil => rfl
  | cons st tail ih =>
    obtain ⟨rs, a⟩ := st
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem represented (w : BraidWord n) {st : Rows n × Int} (h : st ∈ bracketStates w) :
    ∃ ss : List (SmoothRow n), ss.map toRouting = st.1 := by
  induction w generalizing st with
  | nil =>
    simp only [bracketStates, List.mem_singleton] at h
    subst st
    exact ⟨[], rfl⟩
  | cons c tail ih =>
    simp only [bracketStates, List.mem_flatMap] at h
    obtain ⟨⟨rs, a⟩, hr, choice⟩ := h
    obtain ⟨ss, eq⟩ := ih hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at choice
    rcases choice with rfl | rfl
    · exact ⟨(c.index,false) :: ss, by simp only [List.map_cons, eq]; rfl⟩
    · exact ⟨(c.index,true) :: ss, by simp only [List.map_cons, eq]; rfl⟩

private theorem writhe_word (s : Sign) (low : BraidWord left) (high : BraidWord right) :
    writhe (word s low high) = (writhe low + writhe high) + s.exponent := by
  simp only [word, writhe, List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
    Function.comp_def, liftCrossing]
  omega

private theorem paritySign_with_crossing (a : Int) (s : Sign) :
    paritySign (a + s.exponent) = -paritySign a := by
  have residue : (a + s.exponent) % 2 = 1 - a % 2 := by cases s <;> simp [Sign.exponent] <;> omega
  unfold paritySign
  rw [residue]
  split <;> split <;> first | rfl | omega

private theorem count_positive (rows : Rows n) : 0 < componentCount rows := by
  obtain ⟨c, hc, _⟩ := marked_vertex_unique_block rows
  rw [← closedComponents_length]
  exact List.length_pos_of_mem hc

private theorem combine_pair (s : Sign) (a : Int) (low : List (SmoothRow left)) (high : List (SmoothRow right)) :
    let l := low.map toRouting
    let r := high.map toRouting
    loopPowerCoefficient (componentCount (rows .vertical l r) - 1) (a + 3*s.exponent - s.exponent) +
      loopPowerCoefficient (componentCount (rows .capCup l r) - 1) (a + 3*s.exponent + s.exponent) =
      -loopPowerCoefficient ((componentCount l - 1) + (componentCount r - 1)) a := by
  let l := low.map toRouting
  let r := high.map toRouting
  let power := (componentCount l - 1) + (componentCount r - 1)
  have pl := count_positive l
  have pr := count_positive r
  have hv : componentCount (rows .vertical l r) - 1 = power + 1 := by
    rw [count_vertical]
    dsimp [power]
    omega
  have hc : componentCount (rows .capCup l r) - 1 = power := by
    have cap := count_capCup low high
    change componentCount (rows .capCup l r) + 1 = componentCount l + componentCount r at cap
    dsimp [power]
    omega
  change loopPowerCoefficient (componentCount (rows .vertical l r) - 1) (a + 3*s.exponent - s.exponent) +
    loopPowerCoefficient (componentCount (rows .capCup l r) - 1) (a + 3*s.exponent + s.exponent) =
    -loopPowerCoefficient power a
  rw [hv, hc, loopPowerCoefficient]
  cases s <;> simp only [Sign.exponent]
  · rw [show a + 3 * 1 - 1 - 2 = a by omega, show a + 3 * 1 - 1 + 2 = a + 3 * 1 + 1 by omega]
    omega
  · rw [show a + 3 * (-1) - (-1) + 2 = a by omega,
      show a + 3 * (-1) - (-1) - 2 = a + 3 * (-1) + (-1) by omega]
    omega

private theorem bracket_word (s : Sign) (low : BraidWord left) (high : BraidWord right) (e : Int) :
    stateSum (word s low high) (fun rs exp =>
        loopPowerCoefficient (componentCount rs - 1) (e + 3*((writhe low + writhe high)+s.exponent) - exp)) =
      -stateSum low (fun ru a => stateSum high (fun rv b =>
        loopPowerCoefficient ((componentCount ru - 1) + (componentCount rv - 1))
          (e + 3*(writhe low + writhe high) - (a+b)))) := by
  unfold word
  rw [stateSum_cons, ← stateSum_add, stateSum_append, stateSum_lift, ← stateSum_neg]
  apply stateSum_congr
  intro u hu
  obtain ⟨su, eqU⟩ := represented low hu
  rw [stateSum_lift, ← stateSum_neg]
  apply stateSum_congr
  intro v hv
  obtain ⟨sv, eqV⟩ := represented high hv
  let d := e + 3*(writhe low + writhe high) - (u.2+v.2)
  change loopPowerCoefficient (componentCount (rows .vertical u.1 v.1) - 1)
      (e + 3*((writhe low + writhe high)+s.exponent) - (u.2+v.2+s.exponent)) +
    loopPowerCoefficient (componentCount (rows .capCup u.1 v.1) - 1)
      (e + 3*((writhe low + writhe high)+s.exponent) - (u.2+v.2-s.exponent)) =
    -loopPowerCoefficient ((componentCount u.1 - 1) + (componentCount v.1 - 1)) d
  rw [show e + 3*((writhe low + writhe high)+s.exponent) - (u.2+v.2+s.exponent) =
      d + 3*s.exponent - s.exponent by dsimp [d]; omega,
    show e + 3*((writhe low + writhe high)+s.exponent) - (u.2+v.2-s.exponent) =
      d + 3*s.exponent + s.exponent by dsimp [d]; omega]
  rw [← eqU, ← eqV]
  exact combine_pair s d su sv

/-- The normalized Jones coefficient is a double state sum with exponent
and loop exponent given by addition of the contributions from each side. -/
theorem jonesCoefficient_stateSum (s : Sign) (low : BraidWord left) (high : BraidWord right) (e : Int) :
    jonesCoefficient ⟨left + right + 1, word s low high⟩ e =
      paritySign (writhe low + writhe high) * stateSum low (fun ru a => stateSum high (fun rv b =>
        loopPowerCoefficient ((componentCount ru - 1) + (componentCount rv - 1))
          (e + 3*(writhe low + writhe high) - (a+b)))) := by
  change paritySign (writhe (word s low high)) * stateSum (word s low high) (fun rs exp =>
      loopPowerCoefficient (componentCount rs - 1) (e + 3 * writhe (word s low high) - exp)) = _
  rw [writhe_word, bracket_word, paritySign_with_crossing, Int.neg_mul_neg]

end Jones.SingletonCut
