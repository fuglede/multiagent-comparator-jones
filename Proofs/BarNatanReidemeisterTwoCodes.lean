import Proofs.BarNatanColoring
import Proofs.ReidemeisterTwoSmoothing

/-! Cube codes and normalization for an adjacent inverse pair. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open ConcreteCube
open BarNatanColoring (route canonical canonicalBits)
open ReidemeisterTwoSmoothing (block)

variable {n : Nat}

/-- Put an inverse crossing pair at the top of a braid. -/
abbrev pairWord (i : Fin n) (sign : Sign) (w : BraidWord n) : BraidWord n :=
  ⟨i,sign⟩ :: ⟨i,sign.flip⟩ :: w

@[simp] theorem pairWord_length (i : Fin n) (sign : Sign) (w : BraidWord n) :
    (pairWord i sign w).length = w.length+2 := rfl

/-- Keep the old cube code and prescribe the first two bits. -/
def withPrefix {m : Nat} (a b : Bool) (bits : Fin m → Bool) : Fin (m+2) → Bool :=
  Fin.cases a (Fin.cases b bits)

@[simp] theorem withPrefix_zero {m : Nat} (a b : Bool) (bits : Fin m → Bool) :
    withPrefix a b bits 0 = a := rfl
@[simp] theorem withPrefix_one {m : Nat} (a b : Bool) (bits : Fin m → Bool) :
    withPrefix a b bits 1 = b := rfl
@[simp] theorem withPrefix_tail {m : Nat} (a b : Bool) (bits : Fin m → Bool) (j : Fin m) :
    withPrefix a b bits j.succ.succ = bits j := by simp [withPrefix]

def tailBits {m : Nat} (bits : Fin (m+2) → Bool) : Fin m → Bool := fun j => bits j.succ.succ

@[simp] theorem tailBits_prefix {m : Nat} (a b : Bool) (bits : Fin m → Bool) : tailBits (withPrefix a b bits) = bits := by
  funext j; exact withPrefix_tail a b bits j

theorem prefix_tailBits {m : Nat} (bits : Fin (m+2) → Bool) : withPrefix (bits 0) (bits 1) (tailBits bits) = bits := by
  funext j
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) j <;> simp [tailBits]

/-- The oriented sector has two through smoothings. -/
def verticalBits {m : Nat} (s : Sign) (bits : Fin m → Bool) : Fin (m+2) → Bool :=
  match s with
  | .positive => withPrefix false true bits
  | .negative => withPrefix true false bits

/-- The other middle-degree sector has two cap–cup smoothings. -/
def capBits {m : Nat} (s : Sign) (bits : Fin m → Bool) : Fin (m+2) → Bool :=
  match s with
  | .positive => withPrefix true false bits
  | .negative => withPrefix false true bits

def upperBits {m : Nat} (bits : Fin m → Bool) : Fin (m+2) → Bool := withPrefix true true bits

def lowerBits {m : Nat} (bits : Fin m → Bool) : Fin (m+2) → Bool := withPrefix false false bits

def positiveIndex {m : Nat} : Sign → Fin (m+2)
  | .positive => 0
  | .negative => 1

def negativeIndex {m : Nat} : Sign → Fin (m+2)
  | .positive => 1
  | .negative => 0

@[simp] theorem positive_ne_negative {m : Nat} (s : Sign) :
    (positiveIndex (m := m) s) ≠ negativeIndex s := by
  cases s <;> intro eq <;> have h := congrArg Fin.val eq <;> simp [positiveIndex, negativeIndex] at h

@[simp] theorem tail_ne_positive {m : Nat} (s : Sign) (j : Fin m) : j.succ.succ ≠ positiveIndex s := by
  cases s <;> intro eq <;> have h := congrArg Fin.val eq <;> simp [positiveIndex, Fin.succ] at h

@[simp] theorem tail_ne_negative {m : Nat} (s : Sign) (j : Fin m) : j.succ.succ ≠ negativeIndex s := by
  cases s <;> intro eq <;> have h := congrArg Fin.val eq <;> simp [negativeIndex, Fin.succ] at h

theorem upper_iff_bits {m : Nat} (s : Sign) (bits : Fin (m+2) → Bool) :
    bits = upperBits (tailBits bits) ↔ bits (positiveIndex s) = true ∧ bits (negativeIndex s) = true := by
  have rebuild := prefix_tailBits bits
  cases s <;> simp only [positiveIndex, negativeIndex, upperBits] <;> constructor
  · intro h; exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨h0,h1⟩; rw [h0,h1] at rebuild; exact rebuild.symm
  · intro h; exact ⟨congrFun h 1,congrFun h 0⟩
  · rintro ⟨h1,h0⟩; rw [h0,h1] at rebuild; exact rebuild.symm

theorem cap_iff_bits {m : Nat} (s : Sign) (bits : Fin (m+2) → Bool) :
    bits = capBits s (tailBits bits) ↔ bits (positiveIndex s) = true ∧ bits (negativeIndex s) = false := by
  have rebuild := prefix_tailBits bits
  cases s <;> simp only [positiveIndex, negativeIndex, capBits] <;> constructor
  · intro h; exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨h0,h1⟩; rw [h0,h1] at rebuild; exact rebuild.symm
  · intro h; exact ⟨congrFun h 1,congrFun h 0⟩
  · rintro ⟨h1,h0⟩; rw [h0,h1] at rebuild; exact rebuild.symm

theorem vertical_iff_bits {m : Nat} (s : Sign) (bits : Fin (m+2) → Bool) :
    bits = verticalBits s (tailBits bits) ↔ bits (positiveIndex s) = false ∧ bits (negativeIndex s) = true := by
  have rebuild := prefix_tailBits bits
  cases s <;> simp only [positiveIndex, negativeIndex, verticalBits] <;> constructor
  · intro h; exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨h0,h1⟩; rw [h0,h1] at rebuild; exact rebuild.symm
  · intro h; exact ⟨congrFun h 1,congrFun h 0⟩
  · rintro ⟨h1,h0⟩; rw [h0,h1] at rebuild; exact rebuild.symm

def upperFirst : Sign → Routing
  | .positive => .capCup
  | .negative => .vertical

def upperSecond (sign : Sign) : Routing := upperFirst sign.flip

@[simp] theorem tailBits_vertical {m : Nat} (s : Sign) (bits : Fin m → Bool) : tailBits (verticalBits s bits) = bits := by
  cases s <;> simp [verticalBits]
@[simp] theorem tailBits_cap {m : Nat} (s : Sign) (bits : Fin m → Bool) : tailBits (capBits s bits) = bits := by
  cases s <;> simp [capBits]
@[simp] theorem tailBits_upper {m : Nat} (bits : Fin m → Bool) : tailBits (upperBits bits) = bits := tailBits_prefix _ _ _

variable (i : Fin n) (sign : Sign) (w : BraidWord n)

theorem rows_prefix (a b : Bool) (bits : Fin w.length → Bool) : rows (pairWord i sign w) (withPrefix a b bits) =
    block i (route sign a) (route sign.flip b) ++ rows w bits := by
  simp only [pairWord, rows, orientedRows, List.ofFn_succ, List.map_cons]
  rfl

theorem rows_vertical (bits : Fin w.length → Bool) : rows (pairWord i sign w) (verticalBits sign bits) =
    block i .vertical .vertical ++ rows w bits := by
  cases sign <;> rw [verticalBits, rows_prefix] <;> rfl

theorem rows_cap (bits : Fin w.length → Bool) : rows (pairWord i sign w) (capBits sign bits) =
    block i .capCup .capCup ++ rows w bits := by
  cases sign <;> rw [capBits, rows_prefix] <;> rfl

theorem rows_upper (bits : Fin w.length → Bool) : rows (pairWord i sign w) (upperBits bits) =
    block i (upperFirst sign) (upperSecond sign) ++ rows w bits := by
  cases sign <;> rw [upperBits, rows_prefix] <;> rfl

theorem rows_lower (bits : Fin w.length → Bool) : rows (pairWord i sign w) (lowerBits bits) =
    block i (upperSecond sign) (upperFirst sign) ++ rows w bits := by
  cases sign <;> rw [lowerBits, rows_prefix] <;> rfl

private theorem height_prefix {m : Nat} (a b : Bool) (bits : Fin m → Bool) :
    codeHeight (withPrefix a b bits) = codeHeight bits + (if a then 1 else 0) + (if b then 1 else 0) := by
  simp only [codeHeight, List.ofFn_succ, List.countP_cons, withPrefix_zero, withPrefix_tail,
    show (0 : Fin (m+1)).succ = (1 : Fin (m+2)) from rfl, withPrefix_one, id]
  change (List.ofFn bits).countP id + (if b then 1 else 0) + (if a then 1 else 0) = _
  omega

theorem height_vertical {m : Nat} (s : Sign) (bits : Fin m → Bool) : codeHeight (verticalBits s bits) = codeHeight bits+1 := by
  cases s <;> simp [verticalBits, height_prefix]

theorem height_cap {m : Nat} (s : Sign) (bits : Fin m → Bool) : codeHeight (capBits s bits) = codeHeight bits+1 := by
  cases s <;> simp [capBits, height_prefix]

theorem height_upper {m : Nat} (bits : Fin m → Bool) : codeHeight (upperBits bits) = codeHeight bits+2 := by
  simp [upperBits, height_prefix]

theorem height_lower {m : Nat} (bits : Fin m → Bool) : codeHeight (lowerBits bits) = codeHeight bits := by
  simp [lowerBits, height_prefix]

theorem quantumShift_prefix (height localHeight : Nat) :
    quantumShift (pairWord i sign w) (height + localHeight) = quantumShift w height + (localHeight : Int) - 1 := by
  cases sign <;> simp [quantumShift, homologicalDegree, writhe, negativeCrossings,
    pairWord, Sign.flip, Sign.exponent] <;> omega

theorem canonical_bits : (canonical (pairWord i sign w)).bits = verticalBits sign (canonical w).bits := by
  funext j
  cases sign <;> refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) j <;> rfl

theorem knot_cancel : IsKnot ⟨n, pairWord i sign w⟩ ↔ IsKnot ⟨n, w⟩ := by
  unfold IsKnot
  rw [ClosurePermutation.componentCount_eq_cycleCount, ClosurePermutation.componentCount_eq_cycleCount]
  simp [pairWord]

end Jones.Khovanov.BarNatanReidemeisterTwo
