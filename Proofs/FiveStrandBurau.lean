import Proofs.FiveStrandJonesTrace
import Init.Grind

/-!
# The four-dimensional five-strand block is reduced Burau

`V₃`, the standard module with three through strands, has the basis of the
four cup positions. There `e_i` sends the cup at `i` to `d` times itself and a
neighbouring cup to the cup at `i`, and kills the other cups. A diagonal
rescaling takes `1 + weight · e_i` to the reduced Burau generator at
`t = qi²`, as in the four-strand case.

The block traces in `FiveStrandBlocks` are defined by the transfer's left
recursion over diagram states. They agree with the word action on columns
because every state acts compatibly with appending a cap. That is a finite
check over the 42 states, done by `decide`.
-/

namespace Jones.TL₅

open BoundaryMatchingTransfer Lean.Grind SparseLaurent

variable {K : Type} [CommRing K]

abbrev Column4 (K : Type) := Fin 4 → K

theorem fin_four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  obtain ⟨n, h⟩ := i
  match n, h with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

/-- A column supported at a single basis index. -/
def supported (p : Fin 4) (x : K) (j : Fin 4) : K := if j = p then x else 0

def sum4 (f : Fin 4 → K) : K := f 0 + f 1 + f 2 + f 3

/-- The exponent of `d` in `e_i` applied to the cup at `p`: `1` when `p = i`,
`0` for a neighbouring cup, none for a disjoint cup. -/
def capExponent (i p : Fin 4) : Option Nat :=
  if p = i then some 1 else if p.val + 1 = i.val ∨ i.val + 1 = p.val then some 0 else none

def capCoefficient (d : K) (i p : Fin 4) : K :=
  match capExponent i p with
  | some a => d ^ a
  | none => 0

/-- `e_i` on `V₃`. -/
def cap4 (d : K) (i : Fin 4) (u : Column4 K) : Column4 K :=
  supported i (sum4 fun p => capCoefficient d i p * u p)

/-- Word action on `V₃`. The weights multiply the cap terms. -/
def word4 (d : K) (weight : Sign → K) : BraidWord 4 → Column4 K → Column4 K
  | [], u => u
  | c :: w, u => fun j =>
    let tail := word4 d weight w u
    tail j + weight c.sign * cap4 d c.index tail j

/-! ## Compatibility of the states with appending a cap -/

/-- Appending `e_i` to the diagram `m` and applying it to the cup at `p` gives the same monomial
as applying `e_i` first and then `m`. -/
def capCheck (m : State) (i p : Fin 4) : Bool :=
  let first : Option (Nat × Nat) :=
    match capExponent i p, (block3[m.val]!)[i.val]! with
    | some a, some (b, r) => some (a + b, r)
    | _, _ => none
  let appended : Option (Nat × Nat) :=
    match (block3[(capStep m i).2.val]!)[p.val]! with
    | some (b, r) => some ((capStep m i).1 + b, r)
    | none => none
  first == appended

private theorem capChecked_all :
    (List.finRange (41 + 1)).all (fun m => (List.finRange 4).all fun i =>
      (List.finRange 4).all fun p => capCheck m i p) = true := by
  decide +kernel

private theorem capChecked (m : State) (i p : Fin 4) : capCheck m i p = true := by
  have h := List.all_eq_true.mp capChecked_all m (List.mem_finRange m)
  have h := List.all_eq_true.mp h i (List.mem_finRange i)
  exact List.all_eq_true.mp h p (List.mem_finRange p)

private theorem cap_entry (d : K) (m : State) (i p : Fin 4) (r : Nat) :
    capCoefficient d i p * entry block3 d m r i.val =
      d ^ (capStep m i).1 * entry block3 d (capStep m i).2 r p.val := by
  have h := capChecked m i p
  unfold capCheck at h
  unfold capCoefficient entry
  revert h
  generalize capExponent i p = e
  generalize (block3[m.val]!)[i.val]! = x
  generalize (block3[(capStep m i).2.val]!)[p.val]! = y
  generalize (capStep m i).1 = l
  intro h
  cases e with
  | none =>
    cases y with
    | none => simp only []; split <;> grind
    | some pr =>
      obtain ⟨b, r1⟩ := pr
      cases x with
      | none => simp at h
      | some px => obtain ⟨c, r2⟩ := px; simp at h
  | some a =>
    cases x with
    | none =>
      cases y with
      | none => simp only []; grind
      | some pr => obtain ⟨b, r1⟩ := pr; simp at h
    | some px =>
      obtain ⟨c, r2⟩ := px
      cases y with
      | none => simp at h
      | some pr =>
        obtain ⟨b, r1⟩ := pr
        simp only [Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at h
        obtain ⟨hab, hr⟩ := h
        subst hr
        by_cases hr2 : r2 = r <;> simp only [hr2, ↓reduceIte] <;>
          (try rw [← Semiring.pow_add, ← Semiring.pow_add, hab]) <;> grind

private theorem cap_action (d : K) (m : State) (i : Fin 4) (r : Nat) (v : Column4 K) :
    sum4 (fun k => entry block3 d m r k.val * cap4 d i v k) =
      d ^ (capStep m i).1 * sum4 (fun k => entry block3 d (capStep m i).2 r k.val * v k) := by
  have h0 := cap_entry d m i 0 r
  have h1 := cap_entry d m i 1 r
  have h2 := cap_entry d m i 2 r
  have h3 := cap_entry d m i 3 r
  rcases fin_four i with rfl | rfl | rfl | rfl <;>
    simp only [sum4, cap4, supported] at h0 h1 h2 h3 ⊢ <;> grind

private theorem sum4_supported (f : Fin 4 → K) (j : Fin 4) :
    sum4 (fun k => f k * supported j 1 k) = f j := by
  rcases fin_four j with rfl | rfl | rfl | rfl <;> simp [sum4, supported] <;> grind

/-- The left recursion over diagram states agrees with the word action on columns. -/
theorem matrix_action (d : K) (weight : Sign → K) (m : State) (w : BraidWord 4) (r : Nat)
    (j : Fin 4) :
    matrix block3 d weight m w r j.val =
      sum4 (fun k => entry block3 d m r k.val * word4 d weight w (supported j 1) k) := by
  induction w generalizing m with
  | nil => rw [matrix, word4, sum4_supported]
  | cons c w ih =>
    rw [matrix, ih, ih]
    have cap := cap_action d m c.index r (word4 d weight w (supported j 1))
    simp only [word4, sum4] at cap ⊢
    grind

/-! ## The trace of `V₃` is the reduced Burau trace -/

private theorem block3_identity_row :
    (block3[(0 : State).val]!) = #[some (0, 0), some (0, 1), some (0, 2), some (0, 3)] := by
  decide +kernel

private theorem entry_identity (d : K) (r k : Fin 4) :
    entry block3 d 0 r.val k.val = supported r 1 k := by
  unfold entry
  rw [block3_identity_row]
  rcases fin_four r with rfl | rfl | rfl | rfl <;> rcases fin_four k with rfl | rfl | rfl | rfl <;>
    simp [supported] <;> grind

private theorem trace_eq_sum4 (B : BlockData) (d : K) (weight : Sign → K) (m : State) (w : BraidWord 4) :
    trace B 4 d weight m w = sum4 (fun j : Fin 4 => matrix B d weight m w j.val j.val) := by
  simp only [trace, sum4, List.range, List.range.loop, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.val_zero, Fin.val_one, Fin.val_two]
  have three : ((3 : Fin 4) : Nat) = 3 := rfl
  rw [three]
  grind

/-- The trace of `V₃` at the identity state is the trace of the column word action. -/
theorem trace3_word (d : K) (weight : Sign → K) (w : BraidWord 4) :
    trace block3 4 d weight 0 w = sum4 (fun j => word4 d weight w (supported j 1) j) := by
  rw [trace_eq_sum4]
  congr 1
  funext j
  rw [matrix_action]
  have swap : (fun k : Fin 4 => entry block3 d 0 j.val k.val * word4 d weight w (supported j 1) k) =
      fun k => word4 d weight w (supported j 1) k * supported j 1 k := by
    funext k
    rw [entry_identity]
    grind
  rw [swap, sum4_supported]

/-- The reduced Burau generator in the basis whose nontrivial row is the smaller endpoint of the
crossing. -/
def burauGenerator4 (t ti : K) (c : Crossing 4) (u : Column4 K) : Column4 K := fun j =>
  if j = c.index then
    let left := if j.val = 0 then 0 else u ⟨j.val - 1, by omega⟩
    let right := if h : j.val + 1 < 4 then u ⟨j.val + 1, h⟩ else 0
    match c.sign with
    | .positive => t * left - t * u j + right
    | .negative => left - ti * u j + ti * right
  else u j

def generatorWeight (q qi : K) : Sign → K
  | .positive => qi
  | .negative => q

@[simp] private theorem fin4_val_two : ((2 : Fin 4) : Nat) = 2 := rfl
@[simp] private theorem fin4_val_three : ((3 : Fin 4) : Nat) = 3 := rfl

private def scale4 (qi : K) (u : Column4 K) (j : Fin 4) : K := qi ^ j.val * u j

/-- Diagonal rescaling takes the `V₃` generators to reduced Burau generators at `t = qi²`. -/
theorem cup_burauGenerator4 (q qi : K) (h : q * qi = 1) (c : Crossing 4) (u : Column4 K) :
    scale4 qi (fun j => u j + generatorWeight q qi c.sign * cap4 (-q - qi) c.index u j) =
      burauGenerator4 (qi ^ 2) (q ^ 2) c (scale4 qi u) := by
  obtain ⟨i, s⟩ := c
  funext j
  rcases fin_four i with rfl | rfl | rfl | rfl <;> rcases fin_four j with rfl | rfl | rfl | rfl <;>
    cases s <;>
    simp [scale4, generatorWeight, cap4, supported, sum4, capCoefficient, capExponent,
      burauGenerator4] <;> grind

/-- The product of reduced Burau generators on five strands. -/
def burauWord4 (t ti : K) : BraidWord 4 → Column4 K → Column4 K
  | [], u => u
  | c :: w, u => burauGenerator4 t ti c (burauWord4 t ti w u)

/-- The reduced Burau trace of a five-strand word at `t` with inverse `ti`. -/
def standardBurauTrace4 (t ti : K) (w : BraidWord 4) : K :=
  sum4 fun j => burauWord4 t ti w (supported j 1) j

private theorem cap4_scale (d a : K) (i : Fin 4) (u : Column4 K) (j : Fin 4) :
    cap4 d i (fun k => a * u k) j = a * cap4 d i u j := by
  simp only [cap4, supported, sum4]
  split <;> grind

private theorem word4_scale (d : K) (weight : Sign → K) (w : BraidWord 4) (a : K) (u : Column4 K) :
    word4 d weight w (fun k => a * u k) = fun j => a * word4 d weight w u j := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    funext j
    simp only [word4, ih, cap4_scale]
    grind

private theorem word4_conj (q qi : K) (h : q * qi = 1) (w : BraidWord 4) (u : Column4 K) :
    scale4 qi (word4 (-q - qi) (generatorWeight q qi) w u) =
      burauWord4 (qi ^ 2) (q ^ 2) w (scale4 qi u) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [word4, burauWord4, ← ih]
    exact cup_burauGenerator4 q qi h c _

private theorem diagonal_entry (q qi : K) (h : q * qi = 1) (w : BraidWord 4) (j : Fin 4) :
    word4 (-q - qi) (generatorWeight q qi) w (supported j 1) j =
      burauWord4 (qi ^ 2) (q ^ 2) w (supported j 1) j := by
  have inverse : qi ^ j.val * q ^ j.val = 1 := by
    rw [← CommSemiring.mul_pow, CommSemiring.mul_comm qi q, h, Semiring.one_pow]
  have basis : supported j (q ^ j.val) = fun k => q ^ j.val * supported j 1 k := by
    funext k
    by_cases hk : k = j <;> simp [supported, hk, Semiring.mul_one, Semiring.mul_zero]
  have changeBasis : scale4 qi (supported j (q ^ j.val)) = supported j 1 := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [scale4, supported, inverse]
    · simp [scale4, supported, hk, Semiring.mul_zero]
  have move := congrFun (word4_conj q qi h w (supported j (q ^ j.val))) j
  rw [changeBasis, basis, word4_scale] at move
  simp only [scale4] at move
  rw [← Semiring.mul_assoc, inverse, Semiring.one_mul] at move
  exact move

/-- At `d = -q - qi` with `q qi = 1`, the `V₃` trace is the reduced Burau trace at `t = qi²`. -/
theorem trace3_eq_burau (q qi : K) (h : q * qi = 1) (w : BraidWord 4) :
    trace block3 4 (-q - qi) (generatorWeight q qi) 0 w = standardBurauTrace4 (qi ^ 2) (q ^ 2) w := by
  rw [trace3_word, standardBurauTrace4]
  congr 1
  funext j
  exact diagonal_entry q qi h w j

/-! ## The trivial block and the five-strand Burau formula -/

private theorem block5_checked_all : (List.finRange (41 + 1)).all (fun m =>
    ((block5[m.val]!)[0]! == if m.val = 0 then some (0, 0) else none) &&
      (List.finRange 4).all fun i => (capStep m i).2.val != 0) = true := by
  decide +kernel

private theorem block5_checked (m : State) :
    (block5[m.val]!)[0]! = (if m.val = 0 then some (0, 0) else none) ∧
      ∀ i, (capStep m i).2.val ≠ 0 := by
  have h := List.all_eq_true.mp block5_checked_all m (List.mem_finRange m)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies,
    bne_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2⟩

/-- Only the identity diagram survives in the trivial block. -/
theorem matrix5 (d : K) (weight : Sign → K) (m : State) (w : BraidWord 4) :
    matrix block5 d weight m w 0 0 = if m.val = 0 then 1 else 0 := by
  induction w generalizing m with
  | nil =>
    rw [matrix, entry, (block5_checked m).1]
    by_cases h : m.val = 0 <;> simp [h, Semiring.pow_zero]
  | cons c w ih =>
    rw [matrix, ih, ih]
    have step := (block5_checked m).2 c.index
    simp only [step, ↓reduceIte, Semiring.mul_zero, Semiring.add_zero]

theorem trace5_identity (d : K) (weight : Sign → K) (w : BraidWord 4) :
    trace block5 1 d weight 0 w = 1 := by
  simp only [trace, List.range, List.range.loop, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, matrix5]
  simp [Semiring.add_zero]

private theorem cupWeight_eq_generatorWeight (a : Rat) :
    cupWeight a = generatorWeight (a ^ (2 : Int)) (a ^ (-2 : Int)) := by
  funext s
  cases s <;> rfl

private theorem powers_inverse (a : Rat) (ha : a ≠ 0) : a ^ (2 : Int) * a ^ (-2 : Int) = 1 := by
  rw [← Rat.zpow_add ha, show (2 : Int) + -2 = 0 by decide, Rat.zpow_zero]

private theorem powers_squared (a : Rat) (ha : a ≠ 0) (k : Int) :
    (a ^ k) ^ (2 : Nat) = a ^ (k + k) := by
  rw [Rat.pow_succ, Rat.pow_one, Rat.zpow_add ha]

/-- The trace of the five-dimensional block `V₁` at the identity state. -/
def fiveBlockTrace (a : Rat) (w : BraidWord 4) : Rat :=
  trace block1 5 (loopValue a) (cupWeight a) model.identity w

/-- **Five-strand Jones trace formula.** For every five-strand word and every nonzero rational `A`,
with `d = -A² - A⁻²` and `t = A⁻⁴`,
`d · V(A) = (-1)^w A^(-2w) [U₅(d) + U₃(d) · tr Burau(t) + U₁(d) · T₅(A)]`,
where `tr Burau` is the reduced Burau trace and `T₅` the trace of the five-dimensional block. -/
theorem evaluate_jones_burau (a : Rat) (ha : a ≠ 0) (w : BraidWord 4) :
    loopValue a * evaluate a (ExactEvaluator.referencePolynomial ⟨4, w⟩) =
      (parity w : Rat) * a ^ (-2 * writhe w) *
        (U₅ (loopValue a) +
          U₃ (loopValue a) * standardBurauTrace4 (a ^ (-4 : Int)) (a ^ (4 : Int)) w +
          U₁ (loopValue a) * fiveBlockTrace a w) := by
  have t3 := trace3_eq_burau _ _ (powers_inverse a ha) w
  rw [← cupWeight_eq_generatorWeight, powers_squared _ ha, powers_squared _ ha,
    show -(a ^ (2 : Int)) - a ^ (-2 : Int) = loopValue a from rfl,
    show (-2 + -2 : Int) = -4 from rfl, show (2 + 2 : Int) = 4 from rfl] at t3
  have t5 := trace5_identity (loopValue a) (cupWeight a) w
  have hid : model.identity = (0 : State) := rfl
  rw [evaluate_jones_trace a ha, weightedTrace, fiveBlockTrace, hid, t3, t5]
  grind

/-- A unit Jones polynomial forces the exact trace equation at every nonzero rational `A`. -/
theorem unitJones_trace_constraint (a : Rat) (ha : a ≠ 0) (w : BraidWord 4)
    (unit : jonesCoefficient ⟨4, w⟩ = oneCoefficient) :
    loopValue a =
      (parity w : Rat) * a ^ (-2 * writhe w) *
        (U₅ (loopValue a) +
          U₃ (loopValue a) * standardBurauTrace4 (a ^ (-4 : Int)) (a ^ (4 : Int)) w +
          U₁ (loopValue a) * fiveBlockTrace a w) := by
  have eval := evaluate_jones_burau a ha w
  have eq : evaluate a (ExactEvaluator.referencePolynomial ⟨4, w⟩) = evaluate a [(0, 1)] := by
    apply evaluate_congr
    intro e
    rw [ExactEvaluator.referencePolynomial_correct, unit]
    simp [coefficient, oneCoefficient]
  rw [eq] at eval
  simpa [evaluate, Rat.one_mul, Rat.add_zero, Rat.mul_one] using eval

/-- The weight of the Burau trace, `U₃(d) = d (d² - 2)`, is nonzero at every nonzero rational `A`. -/
theorem burauWeight_ne_zero (a : Rat) (ha : a ≠ 0) : U₃ (loopValue a) ≠ 0 := by
  let q := a ^ (2 : Int)
  let qi := a ^ (-2 : Int)
  have inverse : q * qi = 1 := powers_inverse a ha
  have square : 0 ≤ (q - qi) ^ 2 := Lean.Grind.OrderedRing.sq_nonneg
  have qpos : 0 < q := by
    change 0 < a ^ (2 : Int)
    rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, Rat.zpow_natCast]
    have := Lean.Grind.OrderedRing.sq_nonneg (a := a)
    have hne : a ^ 2 ≠ 0 := by
      intro h
      exact ha (by grind)
    grind
  have qipos : 0 < qi := by
    have hq : qi = q⁻¹ := by
      change a ^ (-2 : Int) = (a ^ (2 : Int))⁻¹
      exact Rat.zpow_neg a 2
    rw [hq]
    exact Rat.inv_pos.mpr qpos
  let s := q + qi
  have spos : 0 < s := by grind
  have sq : s ^ 2 = (q - qi) ^ 2 + 4 := by grind
  have big : 0 < s ^ 2 - 2 := by grind
  have prod : 0 < s * (s ^ 2 - 2) := Rat.mul_pos spos big
  change (-q - qi) ^ 3 - 2 * (-q - qi) ≠ 0
  have form : (-q - qi) ^ 3 - 2 * (-q - qi) = -(s * (s ^ 2 - 2)) := by grind
  rw [form]
  grind

/-- For unit Jones polynomial, writhe and the five-dimensional block trace determine the reduced
Burau trace at every nonzero rational `A`. -/
theorem unitJones_burauTrace (a : Rat) (ha : a ≠ 0) (w : BraidWord 4)
    (unit : jonesCoefficient ⟨4, w⟩ = oneCoefficient) :
    standardBurauTrace4 (a ^ (-4 : Int)) (a ^ (4 : Int)) w =
      (loopValue a * (parity w : Rat) * a ^ (2 * writhe w) - U₅ (loopValue a) -
        U₁ (loopValue a) * fiveBlockTrace a w) / U₃ (loopValue a) := by
  let sign : Rat := parity w
  have signSq : sign * sign = 1 := by
    dsimp only [sign, parity]
    split <;> decide +kernel
  have powProd : a ^ (-2 * writhe w) * a ^ (2 * writhe w) = 1 := by
    rw [← Rat.zpow_add ha, show -2 * writhe w + 2 * writhe w = 0 by omega, Rat.zpow_zero]
  let d := loopValue a
  let t := standardBurauTrace4 (a ^ (-4 : Int)) (a ^ (4 : Int)) w
  let f := fiveBlockTrace a w
  have eq : d = sign * a ^ (-2 * writhe w) * (U₅ d + U₃ d * t + U₁ d * f) :=
    unitJones_trace_constraint a ha w unit
  have unscale : d * sign * a ^ (2 * writhe w) = U₅ d + U₃ d * t + U₁ d * f := by
    calc d * sign * a ^ (2 * writhe w)
        = (sign * sign) * (a ^ (-2 * writhe w) * a ^ (2 * writhe w)) *
            (U₅ d + U₃ d * t + U₁ d * f) := by rw [eq]; grind
      _ = U₅ d + U₃ d * t + U₁ d * f := by rw [signSq, powProd]; grind
  have ne := burauWeight_ne_zero a ha
  change t = (d * sign * a ^ (2 * writhe w) - U₅ d - U₁ d * f) / U₃ d
  have num : d * sign * a ^ (2 * writhe w) - U₅ d - U₁ d * f = t * U₃ d := by
    rw [unscale]; grind
  rw [num, Rat.mul_div_cancel ne]

end Jones.TL₅
