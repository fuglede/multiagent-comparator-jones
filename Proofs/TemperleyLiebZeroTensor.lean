import Proofs.TemperleyLiebZeroTrace

/-!
# Local tensor action at zero loop value

Each cap acts on two neighboring binary states. On the states `01` and
`10` its matrix has diagonal entries `a` and `-a`, and both off-diagonal
entries are one, where `a² = -1`.
-/

namespace Jones.TemperleyLiebZero.Tensor

open Lean.Grind

abbrev Coloring := Nat → Bool

/-- Swap the colors on the two sides of the gap `i`. -/
def swapColor (i : Nat) (s : Coloring) : Coloring :=
  fun j => s (ClosurePermutation.swap i j)

@[simp] theorem swapColor_left (i : Nat) (s : Coloring) :
    swapColor i s i = s (i+1) := by
  simp [swapColor, ClosurePermutation.swap]

@[simp] theorem swapColor_right (i : Nat) (s : Coloring) :
    swapColor i s (i+1) = s i := by
  simp [swapColor, ClosurePermutation.swap]

theorem swapColor_fixed (i j : Nat) (s : Coloring) (left : j ≠ i) (right : j ≠ i+1) :
    swapColor i s j = s j := by
  simp [swapColor, ClosurePermutation.swap, left, right]

@[simp] private theorem swapColor_twice (i : Nat) (s : Coloring) :
    swapColor i (swapColor i s) = s := by
  funext j
  simp only [swapColor, ClosurePermutation.swap_involutive]

private theorem swapColor_commute (i j : Nat) (s : Coloring) (apart : i+1 < j ∨ j+1 < i) :
    swapColor i (swapColor j s) = swapColor j (swapColor i s) := by
  funext k
  by_cases leftI : k = i
  · subst k
    rw [swapColor_left, swapColor_fixed j (i+1) _ (by omega) (by omega),
      swapColor_fixed j i _ (by omega) (by omega), swapColor_left]
  by_cases rightI : k = i+1
  · subst k
    rw [swapColor_right, swapColor_fixed j i _ (by omega) (by omega),
      swapColor_fixed j (i+1) _ (by omega) (by omega), swapColor_right]
  by_cases leftJ : k = j
  · subst k
    rw [swapColor_fixed i j _ leftI rightI, swapColor_left, swapColor_left,
      swapColor_fixed i (j+1) _ (by omega) (by omega)]
  by_cases rightJ : k = j+1
  · subst k
    rw [swapColor_fixed i (j+1) _ leftI rightI, swapColor_right, swapColor_right,
      swapColor_fixed i j _ (by omega) (by omega)]
  rw [swapColor_fixed i k _ leftI rightI, swapColor_fixed j k _ leftJ rightJ,
    swapColor_fixed j k _ leftJ rightJ, swapColor_fixed i k _ leftI rightI]

variable {K : Type} [CommRing K]

/-- Action on functions of binary colorings. A cap kills the two equal-color
states and acts by a rank-one matrix on the other two. -/
def cap (a : K) (i : Nat) (f : Coloring → K) (s : Coloring) : K :=
  if s i = s (i+1) then 0 else
    (if s i then -a else a) * f s + f (swapColor i s)

@[simp] theorem cap_zero (a : K) (i : Nat) :
    cap a i (fun _ => 0) = fun _ => 0 := by
  funext s
  simp only [cap, Semiring.mul_zero, Semiring.add_zero, ite_self]

theorem cap_linear (a : K) (i : Nat) (p q : K) (f g : Coloring → K) :
    cap a i (fun t => p * f t + q * g t) =
      fun s => p * cap a i f s + q * cap a i g s := by
  funext s
  unfold cap
  split <;> grind only

theorem cap_square (a : K) (square : a*a = -1) (i : Nat) (f : Coloring → K) :
    cap a i (cap a i f) = fun _ => 0 := by
  funext s
  cases left : s i <;> cases right : s (i+1) <;>
    simp only [cap, swapColor_left, swapColor_right, swapColor_twice, left, right,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;> grind only

theorem cap_commute (a : K) (i j : Nat) (apart : i+1 < j ∨ j+1 < i) (f : Coloring → K) :
    cap a i (cap a j f) = cap a j (cap a i f) := by
  funext s
  have fixedIJ₀ := swapColor_fixed i j s (by omega) (by omega)
  have fixedIJ₁ := swapColor_fixed i (j+1) s (by omega) (by omega)
  have fixedJI₀ := swapColor_fixed j i s (by omega) (by omega)
  have fixedJI₁ := swapColor_fixed j (i+1) s (by omega) (by omega)
  simp only [cap, fixedIJ₀, fixedIJ₁, fixedJI₀, fixedJI₁, swapColor_commute i j s apart]
  by_cases sameI : s i = s (i+1) <;> by_cases sameJ : s j = s (j+1) <;>
    simp only [sameI, sameJ, ite_true, ite_false, Semiring.mul_zero, Semiring.add_zero] <;> grind only

theorem cap_sandwich (a : K) (square : a*a = -1) (i : Nat) (f : Coloring → K) :
    cap a (i+1) (cap a i (cap a (i+1) f)) = cap a (i+1) f := by
  funext s
  have preserveLeft (t : Coloring) : swapColor (i+1) t i = t i :=
    swapColor_fixed (i+1) i t (by omega) (by omega)
  have preserveRight (t : Coloring) : swapColor i t (i+1+1) = t (i+1+1) :=
    swapColor_fixed i (i+1+1) t (by omega) (by omega)
  cases left : s i <;> cases middle : s (i+1) <;> cases right : s (i+1+1) <;>
    simp only [cap, preserveLeft, preserveRight, swapColor_left, swapColor_right,
      swapColor_twice, left, middle, right, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false, Semiring.mul_zero, Semiring.add_zero] <;> grind only

/-- Compose the local operators in the order of the cap word. -/
def action (a : K) (w : Word n) (f : Coloring → K) : Coloring → K :=
  w.foldr (fun i g => cap a i.val g) f

@[simp] theorem action_append (a : K) (u v : Word n) (f : Coloring → K) :
    action a (u++v) f = action a u (action a v f) := List.foldr_append ..

@[simp] theorem action_zero (a : K) (w : Word n) :
    action a w (fun _ => 0) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change cap a i.val (action a w (fun _ => 0)) = _
    rw [ih, cap_zero]

/-- Act by the zero operator on a word that has reduced to zero. -/
def optionAction (a : K) (w : Option (Word n)) (f : Coloring → K) : Coloring → K :=
  match w with
  | none => fun _ => 0
  | some w => action a w f

private theorem optionAction_context (a : K) (front back : Word n) (w : Option (Word n))
    (f : Coloring → K) :
    optionAction a (inContext front back w) f =
      action a front (optionAction a w (action a back f)) := by
  cases w <;> simp [inContext, optionAction]

/-- The binary tensor action descends through the zero-loop cap relations
at every braid width. -/
theorem action_respects (a : K) (square : a*a = -1) {u v : Option (Word n)}
    (h : Rel n u v) (f : Coloring → K) :
    optionAction a u f = optionAction a v f := by
  induction h generalizing f with
  | refl => rfl
  | symm _ ih => exact (ih f).symm
  | trans _ _ left right => exact (left f).trans (right f)
  | square i => exact cap_square a square i.val f
  | commute i j apart => exact cap_commute a i.val j.val apart f
  | sandwich i j adjacent =>
    change cap a i.val (cap a j.val (cap a i.val f)) = cap a i.val f
    rw [← adjacent]
    exact cap_sandwich a square j.val f
  | context front back h ih =>
    rw [optionAction_context, optionAction_context, ih]

/-- The two-site cap matrix, with rows and columns given by pairs of bits. -/
def pairEntry (a : K) (left right left' right' : Bool) : K :=
  if left = right then 0
  else if left = left' ∧ right = right' then if left then -a else a
  else if left = right' ∧ right = left' then 1
  else 0

theorem cap_eq_pairEntries (a : K) (i : Nat) (f : Coloring → K) (s : Coloring) :
    cap a i f s =
      pairEntry a (s i) (s (i+1)) (s i) (s (i+1)) * f s +
      pairEntry a (s i) (s (i+1)) (s (i+1)) (s i) * f (swapColor i s) := by
  cases left : s i <;> cases right : s (i+1) <;>
    simp [cap, pairEntry, left, right, Semiring.one_mul, Semiring.zero_mul, Semiring.add_zero]

/-- The diagonal factor for an unmarked strand in the tensor closure. -/
def quantumWeight (a : K) (s : Bool) : K := if s then -a else a

/-- An unused strand contributes the zero loop value. -/
theorem quantumWeight_sum (a : K) : quantumWeight a false + quantumWeight a true = 0 := by
  simp only [quantumWeight, Bool.false_eq_true, ite_false, ite_true]
  grind only

/-- Closing the right site of a cap with the quantum weights yields the
identity on the left site. -/
theorem pairEntry_partialTrace (a : K) (square : a*a = -1) (left right : Bool) :
    quantumWeight a false * pairEntry a left false right false +
        quantumWeight a true * pairEntry a left true right true =
      if left = right then 1 else 0 := by
  cases left <;> cases right <;>
    simp only [pairEntry, quantumWeight, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false, and_self, and_false, and_true] <;> grind only

/-- The normalized tensor crossing with its scalar phase removed.
The cap coefficient is `-a` at a positive crossing and `a` at a negative one. -/
def unphasedCrossing (a : K) (sign : Sign) (i : Nat) (f : Coloring → K) (s : Coloring) : K :=
  f s + (if sign = .positive then -a else a) * cap a i f s

/-- The one-particle state occupies only column `j`, indicated by a false bit. -/
def oneParticle (j : Nat) : Coloring := fun k => decide (k ≠ j)

private theorem swapColor_oneParticle_left (i : Nat) :
    swapColor i (oneParticle i) = oneParticle (i+1) := by
  funext k
  by_cases left : k = i
  · subst k
    rw [swapColor_left]
    simp [oneParticle]
  by_cases right : k = i+1
  · subst k
    rw [swapColor_right]
    simp [oneParticle]
  rw [swapColor_fixed i k _ left right]
  simp [oneParticle, left, right]

private theorem swapColor_oneParticle_right (i : Nat) :
    swapColor i (oneParticle (i+1)) = oneParticle i := by
  rw [← swapColor_oneParticle_left, swapColor_twice]

/-- On Fox colors, a signed crossing adds the same signed color difference
to both of its incident coordinates. -/
def foxCrossing (sign : Sign) (i : Nat) (v : Nat → K) (j : Nat) : K :=
  if j = i ∨ j = i+1 then
    v j + (if sign = .positive then 1 else -1) * (v i - v (i+1))
  else v j

/-- In the one-particle sector, the tensor crossing is conjugate to the
Fox crossing by the diagonal change of basis `j ↦ (-a)^j`. -/
theorem unphasedCrossing_oneParticle (a : K) (square : a*a = -1)
    (sign : Sign) (i : Nat) (f : Coloring → K) (v : Nat → K)
    (coordinates : ∀ j, f (oneParticle j) = (-a)^j * v j) (j : Nat) :
    unphasedCrossing a sign i f (oneParticle j) =
      (-a)^j * foxCrossing sign i v j := by
  by_cases left : j = i
  · subst j
    rw [unphasedCrossing, cap, swapColor_oneParticle_left, coordinates, coordinates]
    cases sign <;> simp [oneParticle, foxCrossing, Semiring.pow_succ] <;> grind only
  by_cases right : j = i+1
  · subst j
    rw [unphasedCrossing, cap, swapColor_oneParticle_right, coordinates, coordinates]
    cases sign <;> simp [oneParticle, foxCrossing, Semiring.pow_succ] <;> grind only
  have equal : oneParticle j i = oneParticle j (i+1) := by
    simp [oneParticle, Ne.symm left, Ne.symm right]
  simpa only [unphasedCrossing, cap, equal, ite_true, Semiring.mul_zero,
    Semiring.add_zero, foxCrossing, left, right, or_false, ite_false] using coordinates j

/-- Local Fox action on the occupation basis. With neither or both sites
occupied, the local basis vector is fixed. With one site occupied, the
two possible positions carry the elementary Fox block. -/
def exteriorFox (sign : Sign) (i : Nat) (f : Coloring → K) (s : Coloring) : K :=
  if s i = s (i+1) then f s
  else f s + (if sign = .positive then 1 else -1) *
    (if s i then f (swapColor i s) - f s else f s - f (swapColor i s))

private def occupiedIndexSum (cols : Nat) (s : Coloring) : Nat :=
  ((List.range cols).map (fun i => if s i then 0 else i)).sum

private theorem occupiedIndexSum_succ (cols : Nat) (s : Coloring) :
    occupiedIndexSum (cols+1) s = occupiedIndexSum cols s + (if s cols then 0 else cols) := by
  simp [occupiedIndexSum, List.range_succ, List.map_append, List.sum_append]

private theorem occupiedIndexSum_prefix (cols i : Nat) (bound : cols ≤ i) (s : Coloring) :
    occupiedIndexSum cols (swapColor i s) = occupiedIndexSum cols s := by
  induction cols with
  | zero => rfl
  | succ cols ih =>
    rw [occupiedIndexSum_succ, occupiedIndexSum_succ, ih (by omega),
      swapColor_fixed i cols s (by omega) (by omega)]

private theorem occupiedIndexSum_moveRight (cols i : Nat) (bound : i+1 < cols)
    (s : Coloring) (left : s i = false) (right : s (i+1) = true) :
    occupiedIndexSum cols (swapColor i s) = occupiedIndexSum cols s + 1 := by
  induction cols with
  | zero => omega
  | succ cols ih =>
    by_cases earlier : i+1 < cols
    · rw [occupiedIndexSum_succ, occupiedIndexSum_succ, ih earlier,
        swapColor_fixed i cols s (by omega) (by omega)]
      omega
    · have last : cols = i+1 := by omega
      subst cols
      simp only [occupiedIndexSum_succ, occupiedIndexSum_prefix i i (Nat.le_refl i),
        swapColor_left, swapColor_right, left, right, Bool.false_eq_true, ite_false, ite_true]
      omega

/-- The diagonal basis change on a mask multiplies by `(-a)^j` for each
occupied column `j`. -/
def gauge (a : K) (cols : Nat) (f : Coloring → K) (s : Coloring) : K :=
  (-a)^occupiedIndexSum cols s * f s

/-- The occupation-basis tensor crossing with its phase removed is
conjugate to the local Fox action at every width and for every mask. -/
theorem unphasedCrossing_gauge (a : K) (square : a*a = -1) (cols i : Nat)
    (bound : i+1 < cols) (sign : Sign) (f : Coloring → K) (s : Coloring) :
    unphasedCrossing a sign i (gauge a cols f) s =
      gauge a cols (exteriorFox sign i f) s := by
  cases left : s i <;> cases right : s (i+1)
  · simp [unphasedCrossing, cap, gauge, exteriorFox, left, right, Semiring.mul_zero, Semiring.add_zero]
  · rw [unphasedCrossing, cap]
    have moved := occupiedIndexSum_moveRight cols i bound s left right
    cases sign <;> simp [gauge, exteriorFox, left, right, moved, Semiring.pow_succ] <;> grind only
  · rw [unphasedCrossing, cap]
    have moved := occupiedIndexSum_moveRight cols i bound (swapColor i s)
      ((swapColor_left i s).trans right) ((swapColor_right i s).trans left)
    rw [swapColor_twice] at moved
    cases sign <;> simp [gauge, exteriorFox, left, right, moved, Semiring.pow_succ] <;> grind only
  · simp [unphasedCrossing, cap, gauge, exteriorFox, left, right, Semiring.mul_zero, Semiring.add_zero]

/-- Compose the unphased tensor crossings in word order. -/
def tensorWord (a : K) (w : BraidWord n) (f : Coloring → K) : Coloring → K :=
  w.foldr (fun c g => unphasedCrossing a c.sign c.index.val g) f

/-- Compose the local occupation-basis Fox actions in word order. -/
def exteriorFoxWord (w : BraidWord n) (f : Coloring → K) : Coloring → K :=
  w.foldr (fun c g => exteriorFox c.sign c.index.val g) f

theorem tensorWord_gauge (a : K) (square : a*a = -1) (w : BraidWord n) (f : Coloring → K) :
    tensorWord a w (gauge a (n+1) f) = gauge a (n+1) (exteriorFoxWord w f) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change unphasedCrossing a c.sign c.index.val (tensorWord a w (gauge a (n+1) f)) =
      gauge a (n+1) (exteriorFox c.sign c.index.val (exteriorFoxWord w f))
    rw [ih]
    funext s
    exact unphasedCrossing_gauge a square _ _ (by have bound := c.index.isLt; omega) _ _ s

abbrev Operator (K : Type) := (Coloring → K) → Coloring → K

/-- Replace the bit at one column. -/
def setColor (j : Nat) (color : Bool) (s : Coloring) : Coloring :=
  fun k => if k = j then color else s k

@[simp] theorem setColor_at (j : Nat) (color : Bool) (s : Coloring) :
    setColor j color s j = color := ite_eq_left rfl

theorem setColor_off (j k : Nat) (color : Bool) (s : Coloring) (different : k ≠ j) :
    setColor j color s k = s k := ite_eq_right different

@[simp] private theorem setColor_twice (j : Nat) (first second : Bool) (s : Coloring) :
    setColor j second (setColor j first s) = setColor j second s := by
  funext k
  by_cases same : k = j <;> simp [setColor, same]

@[simp] private theorem setColor_current (j : Nat) (s : Coloring) :
    setColor j (s j) s = s := by
  funext k
  by_cases same : k = j <;> simp [setColor, same]

private theorem swapColor_setColor (i j : Nat) (color : Bool) (s : Coloring)
    (left : j ≠ i) (right : j ≠ i+1) :
    swapColor i (setColor j color s) = setColor j color (swapColor i s) := by
  funext k
  by_cases atI : k = i
  · subst k
    rw [swapColor_left, setColor_off _ _ _ _ (Ne.symm right),
      setColor_off _ _ _ _ (Ne.symm left), swapColor_left]
  by_cases atNext : k = i+1
  · subst k
    rw [swapColor_right, setColor_off _ _ _ _ (Ne.symm left),
      setColor_off _ _ _ _ (Ne.symm right), swapColor_right]
  by_cases atJ : k = j
  · subst k
    rw [swapColor_fixed _ _ _ left right, setColor_at, setColor_at]
  rw [swapColor_fixed _ _ _ atI atNext, setColor_off _ _ _ _ atJ,
    setColor_off _ _ _ _ atJ, swapColor_fixed _ _ _ atI atNext]

private def closeInput (j : Nat) (boundary restored : Bool) (f : Coloring → K)
    (s : Coloring) : K :=
  if s j = boundary then f (setColor j restored s) else 0

/-- Sum the two diagonal entries in column `j`, weighted by the two
quantum weights. The resulting operator acts on the remaining columns. -/
def closeColumn (a : K) (j : Nat) (op : Operator K) : Operator K :=
  fun f s =>
    quantumWeight a false * op (closeInput j false (s j) f) (setColor j false s) +
    quantumWeight a true * op (closeInput j true (s j) f) (setColor j true s)

private theorem closeColumn_zero (a : K) (j : Nat) :
    closeColumn a j (fun _ _ => 0) = fun _ _ => 0 := by
  funext f s
  simp [closeColumn, Semiring.mul_zero, Semiring.add_zero]

private theorem closeColumn_id (a : K) (j : Nat) :
    closeColumn a j (fun f => f) = fun _ _ => 0 := by
  funext f s
  simp only [closeColumn, closeInput, setColor_at, ite_true, setColor_twice, setColor_current,
    ← Semiring.right_distrib, quantumWeight_sum, Semiring.zero_mul]

/-- Closing the right column of a cap gives the identity operator. -/
theorem closeColumn_cap (a : K) (square : a*a = -1) (i : Nat) :
    closeColumn a (i+1) (cap a i) = fun f => f := by
  funext f s
  have left (color : Bool) : setColor (i+1) color s i = s i :=
    setColor_off _ _ _ _ (by omega)
  cases color : s i <;>
    simp [closeColumn, closeInput, cap, left, color, quantumWeight, Semiring.mul_zero,
      Semiring.add_zero] <;> grind only

private theorem closeColumn_cap_left (a : K) (i j : Nat) (apart : i+1 < j)
    (op : Operator K) :
    closeColumn a j (fun f => cap a i (op f)) =
      fun f => cap a i (closeColumn a j op f) := by
  funext f s
  simp only [closeColumn, cap, setColor_off _ _ _ _ (show i ≠ j by omega),
    setColor_off _ _ _ _ (show i+1 ≠ j by omega), swapColor_setColor i j _ _ (by omega) (by omega),
    swapColor_fixed i j s (by omega) (by omega)]
  by_cases same : s i = s (i+1) <;> simp only [same, ite_true, ite_false] <;> grind only

private theorem cap_closeInput (a : K) (i j : Nat) (apart : i+1 < j)
    (boundary restored : Bool) (f : Coloring → K) :
    cap a i (closeInput j boundary restored f) =
      closeInput j boundary restored (cap a i f) := by
  funext s
  simp only [cap, closeInput, setColor_off _ _ _ _ (show i ≠ j by omega),
    setColor_off _ _ _ _ (show i+1 ≠ j by omega), swapColor_setColor i j _ _ (by omega) (by omega),
    swapColor_fixed i j s (by omega) (by omega)]
  by_cases same : s i = s (i+1) <;> by_cases closed : s j = boundary <;>
    simp only [same, closed, ite_true, ite_false, Semiring.mul_zero, Semiring.add_zero]

private theorem closeColumn_cap_right (a : K) (i j : Nat) (apart : i+1 < j)
    (op : Operator K) :
    closeColumn a j (fun f => op (cap a i f)) =
      fun f => closeColumn a j op (cap a i f) := by
  funext f s
  simp only [closeColumn, cap_closeInput a i j apart]

private theorem closeColumn_action_left (a : K) (w : Word n) (op : Operator K) :
    closeColumn a (n+1) (fun f => action a w (op f)) =
      fun f => action a w (closeColumn a (n+1) op f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change closeColumn a (n+1) (fun f => cap a i.val (action a w (op f))) = _
    have apart : i.val+1 < n+1 := Nat.succ_lt_succ i.isLt
    rw [closeColumn_cap_left a _ _ apart, ih]
    rfl

private theorem closeColumn_action_right (a : K) (w : Word n) (op : Operator K) :
    closeColumn a (n+1) (fun f => op (action a w f)) =
      fun f => closeColumn a (n+1) op (action a w f) := by
  induction w generalizing op with
  | nil => rfl
  | cons i w ih =>
    change closeColumn a (n+1) (fun f => (fun g => op (cap a i.val g)) (action a w f)) = _
    have apart : i.val+1 < n+1 := Nat.succ_lt_succ i.isLt
    rw [ih (fun g => op (cap a i.val g)), closeColumn_cap_right a _ _ apart]
    rfl

private theorem action_widen (a : K) (w : Word n) (f : Coloring → K) :
    action a (widen w) f = action a w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change cap a i.val (action a (widen w) f) = cap a i.val (action a w f)
    rw [ih]

private theorem closeColumn_unused (a : K) (w : Word n) :
    closeColumn a (n+1) (action a (widen w)) = fun _ _ => 0 := by
  rw [funext (action_widen a w)]
  change closeColumn a (n+1) (fun f => action a w ((fun g => g) f)) = _
  rw [closeColumn_action_left, closeColumn_id]
  funext f
  exact action_zero a w

private theorem closeColumn_capped (a : K) (square : a*a = -1) (front back : Word n) :
    closeColumn a (n+1) (action a (widen front ++ [Fin.last n] ++ widen back)) =
      action a (front++back) := by
  have layout :
      action a (widen front ++ [Fin.last n] ++ widen back) =
        fun f => action a front (cap a n (action a back f)) := by
    funext f
    simp only [action_append, action_widen]
    rfl
  rw [layout, closeColumn_action_left, closeColumn_action_right, closeColumn_cap a square]
  exact (funext (action_append a front back)).symm

/-- Close all unmarked columns, then read the diagonal entry with the
first bit fixed to false. The width counts gaps. -/
def markedTrace (a : K) : Nat → Operator K → K
  | 0, op => op (fun s => if s 0 then 0 else 1) (fun _ => false)
  | n+1, op => markedTrace a n (closeColumn a (n+1) op)

@[simp] theorem markedTrace_zero (a : K) (n : Nat) :
    markedTrace a n (fun _ _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change markedTrace a n (closeColumn a (n+1) (fun _ _ => 0)) = _
    rw [closeColumn_zero, ih]

/-- The marked tensor trace evaluates a cap word to the one-circle
indicator at every braid width. -/
theorem markedTrace_eq_oneCircle (a : K) (square : a*a = -1) (w : Word n) :
    markedTrace a n (action a w) = oneCircle K n (some w) := by
  induction n with
  | zero =>
    cases w with
    | nil => exact ((smoothingTrace K).first).symm
    | cons i _ => exact Fin.elim0 i
  | succ n ih =>
    have h := reduceRight_correct n w
    have same := funext (action_respects a square h)
    change markedTrace a (n+1) (optionAction a (some w)) = (smoothingTrace K).trace (n+1) (some w)
    rw [same, (smoothingTrace K).respects _ h]
    cases reduced : reduceRight n w with
    | zero =>
      change markedTrace a (n+1) (fun _ _ => 0) = 0
      exact markedTrace_zero a _
    | lower u =>
      change markedTrace a n (closeColumn a (n+1) (action a (widen u))) =
        (smoothingTrace K).trace (n+1) (some (widen u))
      rw [closeColumn_unused, markedTrace_zero, (smoothingTrace K).unused u]
    | upper front back =>
      change markedTrace a n (closeColumn a (n+1)
        (action a (widen front ++ [Fin.last n] ++ widen back))) =
        (smoothingTrace K).trace (n+1) (some (widen front ++ [Fin.last n] ++ widen back))
      rw [closeColumn_capped a square, ih, (smoothingTrace K).capped front back]
      change oneCircle K n (some (front++back)) = oneCircle K n (some (back++front))
      simp only [oneCircle, capRows, List.map_append]
      rw [componentCount_cycle]

theorem markedTrace_linear (a : K) (n : Nat) (p q : K) (op other : Operator K) :
    markedTrace a n (fun f s => p * op f s + q * other f s) =
      p * markedTrace a n op + q * markedTrace a n other := by
  induction n generalizing op other with
  | zero => rfl
  | succ n ih =>
    have close :
        closeColumn a (n+1) (fun f s => p * op f s + q * other f s) =
          fun f s => p * closeColumn a (n+1) op f s + q * closeColumn a (n+1) other f s := by
      funext f s
      unfold closeColumn
      grind only
    change markedTrace a n (closeColumn a (n+1) (fun f s => p * op f s + q * other f s)) = _
    rw [close, ih]
    rfl

/-- The marked tensor contraction defines the same closure trace as the
one-circle test and the cap reduction. -/
def closureTrace (a : K) (square : a*a = -1) : ClosureTrace K where
  trace n w := markedTrace a n (optionAction a w)
  zero n := markedTrace_zero a n
  respects := by
    intro n u v h
    exact congrArg (markedTrace a n) (funext (action_respects a square h))
  first := rfl
  unused w := (markedTrace_eq_oneCircle a square _).trans ((smoothingTrace K).unused w)
  capped front back := (markedTrace_eq_oneCircle a square _).trans
    (((smoothingTrace K).capped front back).trans (markedTrace_eq_oneCircle a square _).symm)

/-- The coordinate function of a coloring, restricted to the columns
from zero through the given gap count. -/
def diagonalMask (K : Type) [Zero K] [One K] (s : Coloring) : Nat → Coloring → K
  | 0, t => if t 0 = s 0 then 1 else 0
  | n+1, t => if t (n+1) = s (n+1) then diagonalMask K s n t else 0

private theorem diagonalMask_setColor (K : Type) [Zero K] [One K]
    (s t : Coloring) (n j : Nat) (later : n < j) (c d : Bool) :
    diagonalMask K (setColor j c s) n (setColor j d t) = diagonalMask K s n t := by
  induction n with
  | zero =>
    simp only [diagonalMask, setColor_off _ _ _ _ (show 0 ≠ j by omega)]
  | succ n ih =>
    simp only [diagonalMask, setColor_off _ _ _ _ (show n+1 ≠ j by omega), ih (by omega)]

private theorem closeInput_diagonalMask (s : Coloring) (n : Nat) (c : Bool) :
    closeInput (n+1) c (s (n+1)) (diagonalMask K s n) =
      diagonalMask K (setColor (n+1) c s) (n+1) := by
  funext t
  simp only [closeInput, diagonalMask, setColor_at]
  have restore : diagonalMask K s n (setColor (n+1) (s (n+1)) t) = diagonalMask K s n t := by
    simpa only [setColor_current] using
      diagonalMask_setColor K s t n (n+1) (by omega) (s (n+1)) (s (n+1))
  have boundary : diagonalMask K (setColor (n+1) c s) n t = diagonalMask K s n t := by
    simpa only [setColor_current] using
      diagonalMask_setColor K s t n (n+1) (by omega) c (t (n+1))
  rw [restore, boundary]

/-- Sum a function over masks whose first site is occupied, with the
quantum weight on every other site. -/
def markedSum (a : K) : Nat → (Coloring → K) → K
  | 0, f => f (fun _ => false)
  | n+1, f => markedSum a n (fun s =>
      quantumWeight a false * f (setColor (n+1) false s) +
      quantumWeight a true * f (setColor (n+1) true s))

theorem markedSum_scale (a p : K) (n : Nat) (f : Coloring → K) :
    markedSum a n (fun s => p * f s) = p * markedSum a n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold markedSum
    have factor :
        (fun s => quantumWeight a false * (p * f (setColor (n+1) false s)) +
          quantumWeight a true * (p * f (setColor (n+1) true s))) =
        fun s => p * (quantumWeight a false * f (setColor (n+1) false s) +
          quantumWeight a true * f (setColor (n+1) true s)) := by
      funext s
      grind only
    rw [factor, ih]

/-- The marked tensor trace is the weighted sum of its marked diagonal entries. -/
theorem markedTrace_eq_markedSum (a : K) (n : Nat) (op : Operator K) :
    markedTrace a n op = markedSum a n (fun s => op (diagonalMask K s n) s) := by
  induction n generalizing op with
  | zero =>
    have pin : diagonalMask K (fun _ => false) 0 = fun t => if t 0 then 0 else 1 := by
      funext t
      cases ht : t 0 <;> simp [diagonalMask, ht]
    rw [markedTrace, markedSum, pin]
  | succ n ih =>
    rw [markedTrace, ih, markedSum]
    simp only [closeColumn, closeInput_diagonalMask]

private theorem markedTrace_eq_of_diagonal (a : K) (n : Nat) (op other : Operator K)
    (same : ∀ s, op (diagonalMask K s n) s = other (diagonalMask K s n) s) :
    markedTrace a n op = markedTrace a n other := by
  simp only [markedTrace_eq_markedSum, same]

private theorem occupiedIndexSum_congr (cols : Nat) (s t : Coloring)
    (same : ∀ j < cols, t j = s j) : occupiedIndexSum cols t = occupiedIndexSum cols s := by
  induction cols with
  | zero => rfl
  | succ cols ih =>
    rw [occupiedIndexSum_succ, occupiedIndexSum_succ, same cols (by omega),
      ih (fun j bound => same j (by omega))]

theorem diagonalMask_ite (n : Nat) (s t : Coloring) :
    diagonalMask K s n t = if ∀ j ≤ n, t j = s j then 1 else 0 := by
  classical
  induction n with
  | zero =>
    have same : (∀ j ≤ 0, t j = s j) ↔ t 0 = s 0 := by
      constructor
      · exact fun h => h 0 (Nat.le_refl 0)
      · intro h j hj
        rwa [show j = 0 by omega]
    simp only [diagonalMask, same]
  | succ n ih =>
    have same : (∀ j ≤ n+1, t j = s j) ↔ (∀ j ≤ n, t j = s j) ∧ t (n+1) = s (n+1) := by
      constructor
      · intro h
        exact ⟨fun j hj => h j (by omega), h (n+1) (Nat.le_refl _)⟩
      · rintro ⟨h,last⟩ j hj
        by_cases inside : j ≤ n
        · exact h j inside
        · rwa [show j = n+1 by omega]
    by_cases earlier : ∀ j ≤ n, t j = s j <;> by_cases endBit : t (n+1) = s (n+1) <;>
      simp [diagonalMask, same, ih, earlier, endBit]

private theorem gauge_diagonalMask (a : K) (n : Nat) (s : Coloring) :
    gauge a (n+1) (diagonalMask K s n) = fun t =>
      (-a)^occupiedIndexSum (n+1) s * diagonalMask K s n t := by
  funext t
  classical
  by_cases same : ∀ j ≤ n, t j = s j
  · simp only [gauge, occupiedIndexSum_congr (n+1) s t (fun j hj => same j (by omega))]
  · simp only [gauge, diagonalMask_ite, same, ite_false, Semiring.mul_zero]

private theorem tensorWord_scale (a p : K) (w : BraidWord n) (f : Coloring → K) :
    tensorWord a w (fun s => p * f s) = fun s => p * tensorWord a w f s := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change unphasedCrossing a c.sign c.index.val (tensorWord a w (fun s => p * f s)) =
      fun s => p * unphasedCrossing a c.sign c.index.val (tensorWord a w f) s
    rw [ih]
    have capScale := cap_linear a c.index.val p 0 (tensorWord a w f) (tensorWord a w f)
    simp only [Semiring.zero_mul, Semiring.add_zero] at capScale
    funext s
    simp only [unphasedCrossing, capScale]
    grind only

/-- Diagonal gauge factors cancel in the marked trace. This identifies
the tensor trace with the marked closure of the occupation-basis Fox action. -/
theorem markedTrace_tensorWord_eq_exteriorFox (a : K) (square : a*a = -1) (w : BraidWord n) :
    markedTrace a n (tensorWord a w) = markedTrace a n (exteriorFoxWord w) := by
  apply markedTrace_eq_of_diagonal
  intro s
  let exponent := occupiedIndexSum (n+1) s
  have middle := congrFun (tensorWord_gauge a square w (diagonalMask K s n)) s
  rw [gauge_diagonalMask, tensorWord_scale] at middle
  change (-a)^exponent * tensorWord a w (diagonalMask K s n) s =
    (-a)^exponent * exteriorFoxWord w (diagonalMask K s n) s at middle
  have base : a * (-a) = 1 := by grind only
  have inverse : a^exponent * (-a)^exponent = 1 := by
    rw [← CommSemiring.mul_pow, base, Semiring.one_pow]
  have cancel := congrArg (a^exponent * ·) middle
  simpa only [← Semiring.mul_assoc, inverse, Semiring.one_mul] using cancel

end Jones.TemperleyLiebZero.Tensor
