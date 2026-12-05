import Proofs.ThreeStrandSmoothing

/-!
# The three-strand Burau trace in coefficient form

Work with formal integer Laurent coefficients. Write the rescaled
crossing as `1 + A^(-2s) E_i` for sign exponent `s`. Its action on
columns is the reduced Burau matrix at `t = A⁻⁴`. The two-dimensional
representation accounts for four of the five boundary matchings. The
through matching's trace has the additional term `A⁴ + A⁻⁴`.
-/

namespace Jones.TL₃

abbrev Coefficients := Int → Int
abbrev Column := Coefficients × Coefficients

/-- Shift the input exponent by `k`, i.e. multiply by `A^(-k)`. -/
def shift (k : Int) (p : Coefficients) : Coefficients := fun e => p (e + k)

def delta (p : Coefficients) : Coefficients := fun e => -p (e - 2) - p (e + 2)

def colAdd (u v : Column) : Column :=
  (fun e => u.1 e + v.1 e, fun e => u.2 e + v.2 e)

def colShift (k : Int) (u : Column) : Column :=
  (shift k u.1, shift k u.2)

private def colDelta (u : Column) : Column := (delta u.1, delta u.2)

/-- The positive and negative crossings are built from the same
cap-and-cup operator. These two matrices have entries `δ, A²` in the
first row, or `A⁻², δ` in the second row, with the other row zero. -/
def capOp (i : Fin 2) (u : Column) : Column :=
  if i.val = 0 then
    (fun e => delta u.1 e + shift (-2) u.2 e, fun _ => 0)
  else
    (fun _ => 0, fun e => shift 2 u.1 e + delta u.2 e)

/-- Left multiplication by a reduced Burau generator in the variable
`t = A⁻⁴`, applied to a column of Laurent coefficients. -/
def crossingOp (c : Crossing 2) (u : Column) : Column :=
  colAdd u (colShift (2 * c.sign.exponent) (capOp c.index u))

private def matchingOp : Matching → Column → Column
  | .through, u => u
  | .capCup i j, u => if i = j then capOp i u else capOp i (capOp j u)

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases z : i.val = 0
  · exact .inl (Fin.ext z)
  · exact .inr (Fin.ext (by omega))

private theorem capOp_add (i : Fin 2) (u v : Column) :
    capOp i (colAdd u v) = colAdd (capOp i u) (capOp i v) := by
  rcases fin_two i with rfl | rfl <;> apply Prod.ext <;> funext e <;>
    simp [capOp, colAdd, delta, shift] <;> omega

private theorem capOp_shift (i : Fin 2) (k : Int) (u : Column) :
    capOp i (colShift k u) = colShift k (capOp i u) := by
  rcases fin_two i with rfl | rfl <;> apply Prod.ext <;> funext e <;>
    simp [capOp, colShift, delta, shift, Int.sub_eq_add_neg, Int.add_assoc,
      Int.add_comm]

private theorem capOp_delta (i : Fin 2) (u : Column) :
    capOp i (colDelta u) = colDelta (capOp i u) := by
  rcases fin_two i with rfl | rfl <;> apply Prod.ext <;> funext e <;>
    simp [capOp, colDelta, delta, shift, Int.sub_eq_add_neg, Int.add_assoc,
      Int.add_comm, Int.add_left_comm] <;> omega

private theorem capOp_square (i : Fin 2) (u : Column) :
    capOp i (capOp i u) = colDelta (capOp i u) := by
  rcases fin_two i with rfl | rfl <;> apply Prod.ext <;> funext e <;>
    simp [capOp, colDelta, delta, shift]

private theorem capOp_triple (i j : Fin 2) (h : i ≠ j) (u : Column) :
    capOp i (capOp j (capOp i u)) = capOp i u := by
  rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl <;>
    first
    | exact (h rfl).elim
    | apply Prod.ext <;> funext e <;> simp [capOp, delta, shift, Int.sub_eq_add_neg, Int.add_assoc]

private theorem matchingOp_add (m : Matching) (u v : Column) :
    matchingOp m (colAdd u v) = colAdd (matchingOp m u) (matchingOp m v) := by
  cases m with
  | through => rfl
  | capCup i j =>
    simp only [matchingOp]
    split <;> simp only [capOp_add]

private theorem matchingOp_shift (m : Matching) (k : Int) (u : Column) :
    matchingOp m (colShift k u) = colShift k (matchingOp m u) := by
  cases m with
  | through => rfl
  | capCup i j =>
    simp only [matchingOp]
    split <;> simp only [capOp_shift]

private theorem matchingOp_capOp (m : Matching) (i : Fin 2) (u : Column) :
    matchingOp m (capOp i u) =
      let step := appendSmoothing m (i, true)
      if step.1 = 0 then matchingOp step.2 u else colDelta (matchingOp step.2 u) := by
  cases m with
  | through => simp [appendSmoothing, matchingOp]
  | capCup p q =>
    simp only [appendSmoothing]
    by_cases qEq : q = i
    · subst q
      simp only [↓reduceIte, Nat.one_ne_zero, matchingOp]
      by_cases pEq : p = i
      · simp only [pEq, ite_true, capOp_square]
      · simp only [pEq, ite_false, capOp_square, capOp_delta]
    · by_cases pEq : p = q
      · subst p
        simp only [qEq, matchingOp, ↓reduceIte]
      · have iEq : p = i := by
          rcases fin_two p with rfl | rfl <;> rcases fin_two q with rfl | rfl <;>
            rcases fin_two i with rfl | rfl <;> simp_all
        subst p
        simp only [qEq, ↓reduceIte, matchingOp, Ne.symm qEq]
        exact capOp_triple _ _ (Ne.symm qEq) _

/-- The coefficient column of the reduced Burau product. The word is
processed by multiplying each generator on the left of the tail. -/
def burauColumn : BraidWord 2 → Column → Column
  | [], u => u
  | c :: w, u => crossingOp c (burauColumn w u)

def xAxis : Column := (oneCoefficient, fun _ => 0)
def yAxis : Column := (fun _ => 0, oneCoefficient)

private def matchingTrace (m : Matching) (w : BraidWord 2) (e : Int) : Int :=
  (matchingOp m (burauColumn w xAxis)).1 e +
    (matchingOp m (burauColumn w yAxis)).2 e

/-- Trace of the coefficient-valued Burau matrix. -/
def burauTrace (w : BraidWord 2) : Coefficients := matchingTrace .through w

theorem burauTrace_diagonal (w : BraidWord 2) (e : Int) :
    burauTrace w e = (burauColumn w xAxis).1 e + (burauColumn w yAxis).2 e := rfl

private def throughTerm (m : Matching) (e : Int) : Int :=
  match m with
  | .through => oneCoefficient (e - 4) + oneCoefficient (e + 4)
  | .capCup _ _ => 0

private def modeledTrace (m : Matching) (w : BraidWord 2) (e : Int) : Int :=
  matchingTrace m w e + throughTerm m e

private theorem modeledTrace_nil (m : Matching) (e : Int) :
    modeledTrace m [] e = loopPowerCoefficient (closes m - 1) e := by
  cases m with
  | through =>
    simp only [modeledTrace, matchingTrace, matchingOp, burauColumn, xAxis, yAxis,
      throughTerm, closes, show 3 - 1 = 2 by decide, loopPowerCoefficient]
    rw [show e - 2 - 2 = e - 4 by omega, show e + 2 + 2 = e + 4 by omega,
      show e - 2 + 2 = e by omega, show e + 2 - 2 = e by omega]
    omega
  | capCup i j =>
    rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl <;>
      simp [modeledTrace, matchingTrace, matchingOp, burauColumn, xAxis,
        yAxis, throughTerm, closes, loopPowerCoefficient, capOp, delta, shift, Int.add_assoc]

private theorem modeledTrace_cons (m : Matching) (c : Crossing 2) (w : BraidWord 2) (e : Int) :
    modeledTrace m (c :: w) e = modeledTrace m w e +
      let step := appendSmoothing m (c.index, true)
      let k := e + 2 * c.sign.exponent
      if step.1 = 0 then modeledTrace step.2 w k
      else -modeledTrace step.2 w (k - 2) - modeledTrace step.2 w (k + 2) := by
  have ht (x : Int) : throughTerm (appendSmoothing m (c.index, true)).2 x = 0 := by
    cases m <;> rfl
  simp only [modeledTrace, matchingTrace, burauColumn, crossingOp, matchingOp_add,
    matchingOp_shift, matchingOp_capOp, ht, Int.add_zero]
  split <;> simp [colAdd, colShift, colDelta, shift, delta] <;> omega

private def choicesStates : BraidWord 2 → List (List Smoothing × Int)
  | [] => [([], 0)]
  | c :: w =>
    (choicesStates w).flatMap fun (rs, weight) =>
      [((c.index, false) :: rs, weight), ((c.index, true) :: rs, weight - 2 * c.sign.exponent)]

private def stateCoefficient (m : Matching) (state : List Smoothing × Int) (e : Int) : Int :=
  loopPowerCoefficient (smoothingCount m state.1 - 1) (e - state.2)

private def rescaledBracket (m : Matching) (w : BraidWord 2) (e : Int) : Int :=
  ((choicesStates w).map fun st => stateCoefficient m st e).sum

private theorem smoothingCount_pos (m : Matching) (choices : List Smoothing) : 0 < smoothingCount m choices := by
  induction choices generalizing m with
  | nil =>
    cases m <;> simp [smoothingCount, closes]
    split <;> decide
  | cons c cs ih =>
    have step := ih (appendSmoothing m c).2
    exact Nat.lt_of_lt_of_le step (Nat.le_add_left _ _)

private theorem stateCoefficient_vertical (m : Matching) (i : Fin 2)
    (rs : List Smoothing) (weight e : Int) :
    stateCoefficient m ((i, false) :: rs, weight) e =
      stateCoefficient m (rs, weight) e := by
  simp [stateCoefficient, smoothingCount, appendSmoothing]

private theorem stateCoefficient_cap (m : Matching) (i : Fin 2)
    (rs : List Smoothing) (weight e s : Int) :
    stateCoefficient m ((i, true) :: rs, weight - 2 * s) e =
      let step := appendSmoothing m (i, true)
      let k := e + 2 * s
      if step.1 = 0 then stateCoefficient step.2 (rs, weight) k
      else -stateCoefficient step.2 (rs, weight) (k - 2) -
        stateCoefficient step.2 (rs, weight) (k + 2) := by
  let step := appendSmoothing m (i, true)
  have loop : step.1 = 0 ∨ step.1 = 1 := by
    cases m with
    | through => exact .inl rfl
    | capCup p q =>
      change (if q = i then 1 else 0) = 0 ∨ (if q = i then 1 else 0) = 1
      by_cases h : q = i <;> simp [h]
  let k := e + 2 * s
  change loopPowerCoefficient (step.1 + smoothingCount step.2 rs - 1) (e - (weight - 2 * s)) =
    if step.1 = 0 then stateCoefficient step.2 (rs, weight) k
    else -stateCoefficient step.2 (rs, weight) (k - 2) - stateCoefficient step.2 (rs, weight) (k + 2)
  have shift : e - (weight - 2 * s) = k - weight := by dsimp [k]; omega
  rw [shift]
  rcases loop with h | h
  · simp [h, stateCoefficient]
  · have pos := smoothingCount_pos step.2 rs
    rw [h, show 1 + smoothingCount step.2 rs - 1 = (smoothingCount step.2 rs - 1) + 1 by omega,
      loopPowerCoefficient]
    simp only [Nat.one_ne_zero, ite_false, stateCoefficient]
    rw [show k - weight - 2 = k - 2 - weight by omega,
      show k - weight + 2 = k + 2 - weight by omega]

private theorem rescaledBracket_cons (m : Matching) (c : Crossing 2) (w : BraidWord 2) (e : Int) :
    rescaledBracket m (c :: w) e = rescaledBracket m w e +
      let step := appendSmoothing m (c.index, true)
      let k := e + 2 * c.sign.exponent
      if step.1 = 0 then rescaledBracket step.2 w k
      else -rescaledBracket step.2 w (k - 2) - rescaledBracket step.2 w (k + 2) := by
  simp only [rescaledBracket, choicesStates, List.map_flatMap]
  split
  · rename_i h
    induction choicesStates w with
    | nil => rfl
    | cons st sts ih =>
      obtain ⟨rs, weight⟩ := st
      simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.sum_cons, stateCoefficient_vertical, stateCoefficient_cap, h, ↓reduceIte] at ih ⊢
      omega
  · rename_i h
    induction choicesStates w with
    | nil => rfl
    | cons st sts ih =>
      obtain ⟨rs, weight⟩ := st
      simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.sum_cons, stateCoefficient_vertical, stateCoefficient_cap, h, ↓reduceIte] at ih ⊢
      omega

private theorem rescaledBracket_trace (m : Matching) (w : BraidWord 2) (e : Int) :
    rescaledBracket m w e = modeledTrace m w e := by
  induction w generalizing m e with
  | nil =>
    rw [modeledTrace_nil]
    simp [rescaledBracket, choicesStates, stateCoefficient, smoothingCount]
  | cons c w ih =>
    rw [rescaledBracket_cons, modeledTrace_cons]
    simp only [ih]

def writhe (w : BraidWord 2) : Int :=
  (w.map fun c => c.sign.exponent).sum

private theorem choicesStates_bracketStates (w : BraidWord 2) :
    bracketStates w =
      (choicesStates w).map fun (rs, weight) => (smoothingRows rs, weight + writhe w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [bracketStates, ih, choicesStates, List.flatMap_map, List.map_flatMap,
      List.map_cons, List.map_nil, writhe, List.sum_cons, smoothingRows, Smoothing.routing,
      Bool.false_eq_true, ite_false, ite_true]
    congr 1
    funext p
    obtain ⟨rs, weight⟩ := p
    simp only [Prod.mk.injEq, List.cons.injEq, true_and]
    constructor <;> (try simp only [and_true]) <;> omega

/-- Jones' three-strand trace formula in the challenge's coefficient
conventions. The shift and sign give `(-sqrt t)^w`, and the two
additional monomials are `t + t⁻¹` at `t = A⁻⁴`. -/
theorem jonesCoefficient_burau (w : BraidWord 2) (e : Int) :
    jonesCoefficient ⟨2, w⟩ e =
      (if writhe w % 2 = 0 then 1 else -1) *
        (burauTrace w (e + 2 * writhe w) +
          (oneCoefficient (e + 2 * writhe w - 4) +
            oneCoefficient (e + 2 * writhe w + 4))) := by
  change jonesCoefficient ⟨2, w⟩ e =
    (if writhe w % 2 = 0 then 1 else -1) * modeledTrace .through w (e + 2 * writhe w)
  rw [← rescaledBracket_trace]
  simp only [jonesCoefficient, choicesStates_bracketStates, rescaledBracket, List.map_map,
    Function.comp_def, smoothing_componentCount, stateCoefficient]
  have shift (a : Int) : e + 3 * writhe w - (a + writhe w) = e + 2 * writhe w - a := by omega
  simp only [writhe] at shift ⊢
  simp only [shift]
  rfl

end Jones.TL₃
