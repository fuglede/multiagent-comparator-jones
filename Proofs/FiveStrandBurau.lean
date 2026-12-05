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

open BoundaryMatchingTransfer Lean.Grind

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

end Jones.TL₅
