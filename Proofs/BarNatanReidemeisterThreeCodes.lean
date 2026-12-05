import Proofs.BarNatanColoring
import Proofs.ReidemeisterThreeColors

/-! Resolve the three leading crossings of a positive braid relation. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree

open ConcreteCube
open BarNatanColoring (canonical)
open ReidemeisterThreeSmoothing (Side Sector Arrow bits firstGap middleGap wideGap)
open ReidemeisterThreeSmoothing (wideCrossedRows crossedCount)

variable {n : Nat}

/-- The two positive words in an adjacent Artin braid relation. -/
abbrev word (i j : Fin n) (side : Side) (tail : BraidWord n) : BraidWord n :=
  ⟨wideGap i j (firstGap side), .positive⟩ :: ⟨wideGap i j (middleGap side), .positive⟩ ::
    ⟨wideGap i j (firstGap side), .positive⟩ :: tail

/-- Prepend the three local bits to the code of the common suffix. -/
def withPrefix {m : Nat} (s : Sector) (tail : Fin m → Bool) : Fin (m+3) → Bool :=
  Fin.cases (bits s).1 (Fin.cases (bits s).2.1 (Fin.cases (bits s).2.2 tail))

def tailBits {m : Nat} (code : Fin (m+3) → Bool) : Fin m → Bool := fun k => code k.succ.succ.succ

def sectorOf {m : Nat} (code : Fin (m+3) → Bool) : Sector :=
  match code 0, code 1, code 2 with
  | false, false, false => .none
  | true, false, false => .first
  | false, true, false => .middle
  | false, false, true => .last
  | true, true, false => .firstMiddle
  | true, false, true => .outer
  | false, true, true => .middleLast
  | true, true, true => .all

@[simp] theorem prefix_zero {m : Nat} (s : Sector) (tail : Fin m → Bool) :
    withPrefix s tail 0 = (bits s).1 := rfl
@[simp] theorem prefix_one {m : Nat} (s : Sector) (tail : Fin m → Bool) :
    withPrefix s tail 1 = (bits s).2.1 := rfl
@[simp] theorem prefix_two {m : Nat} (s : Sector) (tail : Fin m → Bool) :
    withPrefix s tail 2 = (bits s).2.2 := rfl
@[simp] theorem prefix_tail {m : Nat} (s : Sector) (tail : Fin m → Bool) (k : Fin m) :
    withPrefix s tail k.succ.succ.succ = tail k := by simp [withPrefix]

@[simp] theorem tailBits_prefix {m : Nat} (s : Sector) (tail : Fin m → Bool) :
    tailBits (withPrefix s tail) = tail := by funext k; exact prefix_tail s tail k

@[simp] theorem sectorOf_prefix {m : Nat} (s : Sector) (tail : Fin m → Bool) :
    sectorOf (withPrefix s tail) = s := by cases s <;> rfl

private theorem bits_sectorOf {m : Nat} (code : Fin (m+3) → Bool) :
    bits (sectorOf code) = (code 0,code 1,code 2) := by
  cases h0 : code 0 <;> cases h1 : code 1 <;> cases h2 : code 2 <;> simp [sectorOf, bits, h0, h1, h2]

theorem prefix_sectorOf {m : Nat} (code : Fin (m+3) → Bool) :
    withPrefix (sectorOf code) (tailBits code) = code := by
  funext k
  refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun v => Fin.cases ?_ (fun _ => ?_) v) u) k
  · simp [bits_sectorOf]
  · change withPrefix (sectorOf code) (tailBits code) 1 = code 1
    simp [bits_sectorOf]
  · change withPrefix (sectorOf code) (tailBits code) 2 = code 2
    simp [bits_sectorOf]
  · simp [tailBits]

def localHeight : Sector → Nat
  | .none => 0
  | .first | .middle | .last => 1
  | .firstMiddle | .outer | .middleLast => 2
  | .all => 3

theorem height_prefix {m : Nat} (s : Sector) (tail : Fin m → Bool) :
    codeHeight (withPrefix s tail) = codeHeight tail + localHeight s := by
  simp only [codeHeight, List.ofFn_succ, List.countP_cons, prefix_zero, prefix_tail,
    show (0 : Fin (m+2)).succ = (1 : Fin (m+3)) from rfl, prefix_one,
    show (0 : Fin (m+1)).succ.succ = (2 : Fin (m+3)) from rfl, prefix_two, id]
  change ((List.ofFn tail).countP id + _) + _ + _ = _
  cases s <;> rfl

theorem rows_prefix (i j : Fin n) (side : Side) (w : BraidWord n) (s : Sector)
    (tail : Fin w.length → Bool) :
    rows (word i j side w) (withPrefix s tail) = ReidemeisterThreeSmoothing.rows i j side s ++ rows w tail := by
  simp only [word, rows, orientedRows, List.ofFn_succ, List.map_cons]
  rfl

theorem quantumShift_prefix (i j : Fin n) (side : Side) (w : BraidWord n) (h : Nat) (s : Sector) :
    quantumShift (word i j side w) (h + localHeight s) =
      quantumShift w h + (localHeight s : Int) + 3 := by
  simp [quantumShift, homologicalDegree, writhe, negativeCrossings, word, Sign.exponent]
  omega

theorem canonical_bits (i j : Fin n) (side : Side) (w : BraidWord n) :
    (canonical (word i j side w)).bits = withPrefix .none (canonical w).bits := by
  funext k
  refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun v => Fin.cases ?_ (fun _ => ?_) v) u) k <;> rfl

/-- The positive braid words have equal knot status for every common suffix. -/
theorem knot_relation (i j : Fin n) (adjacent : i.val+1 = j.val) (w : BraidWord n) :
    IsKnot ⟨n,word i j .aba w⟩ ↔ IsKnot ⟨n,word i j .bab w⟩ := by
  let tail := w.map fun c => (c.index,Routing.crossed)
  change componentCount (wideCrossedRows i j .aba ++ tail) = 1 ↔
    componentCount (wideCrossedRows i j .bab ++ tail) = 1
  rw [crossedCount i j adjacent tail]

end Jones.Khovanov.BarNatanReidemeisterThree
