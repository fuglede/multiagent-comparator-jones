import Proofs.BarNatanReidemeisterThreeLocalD

/-! Decompose the idempotent differential into a suffix part and the local cube edges. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree.SectorState

open Classical ConcreteCube
open BarNatan (differential downFlag setState)
open Linearization (sum sum_map_eq sum_cons)
open Pivot (Vector basis)
open ReidemeisterThreeSmoothing (Side Sector Arrow bits)

variable {n : Nat} {i j : Fin n} {w : BraidWord n} {side : Side}

private abbrev Node (side : Side) := State (word i j side w)

private def term (v : Vector (Node (i := i) (j := j) (w := w) side))
    (u : Node (i := i) (j := j) (w := w) side) (k : Fin (word i j side w).length) : Bool :=
  downFlag u k && v (setState u k false)

private theorem localD_restrict (a : Arrow) (v : Vector (Node (i := i) (j := j) (w := w) side))
    (u : SectorState i j side w a.target) :
    localD a (v ∘ Subtype.val) u = term v u.val (arrowIndex a) := by
  by_cases h : downFlag u.val (arrowIndex a) = true
  · simp [localD, h, term, predecessor]
  · simp [localD, h, term]

/-- The part of the idempotent differential supported on the three local crossings. -/
def headD (v : Vector (Node (i := i) (j := j) (w := w) side)) :
    (s : Sector) → SectorState i j side w s → Bool
  | .none, _ => false
  | .first, u => localD .noneFirst (v ∘ Subtype.val) u
  | .middle, u => localD .noneMiddle (v ∘ Subtype.val) u
  | .last, u => localD .noneLast (v ∘ Subtype.val) u
  | .firstMiddle, u => localD .middleFirstMiddle (v ∘ Subtype.val) u ^^ localD .firstFirstMiddle (v ∘ Subtype.val) u
  | .outer, u => localD .lastOuter (v ∘ Subtype.val) u ^^ localD .firstOuter (v ∘ Subtype.val) u
  | .middleLast, u => localD .lastMiddleLast (v ∘ Subtype.val) u ^^ localD .middleMiddleLast (v ∘ Subtype.val) u
  | .all, u => localD .middleLastAll (v ∘ Subtype.val) u ^^
      (localD .outerAll (v ∘ Subtype.val) u ^^ localD .firstMiddleAll (v ∘ Subtype.val) u)

private theorem headD_terms {s : Sector} (v : Vector (Node (i := i) (j := j) (w := w) side))
    (u : SectorState i j side w s) :
    headD v s u = (term v u.val 0 ^^ (term v u.val 1 ^^ term v u.val 2)) := by
  have off (k : Fin (word i j side w).length) (h : withPrefix s u.suffixBits k = false) :
      term v u.val k = false := by
    have low := u.rebuild ▸ h
    simp [term, downFlag, low]
  have first (empty : (bits s).1 = false) : term v u.val 0 = false := off 0 empty
  have middle (empty : (bits s).2.1 = false) : term v u.val 1 = false := off 1 empty
  have last (empty : (bits s).2.2 = false) : term v u.val 2 = false := off 2 empty
  cases s
  · simp [headD, first rfl, middle rfl, last rfl]
  · rw [headD, localD_restrict .noneFirst v u, middle rfl, last rfl]
    simp only [arrowIndex, Bool.xor_false]
  · rw [headD, localD_restrict .noneMiddle v u, first rfl, last rfl]
    simp only [arrowIndex, Bool.false_xor, Bool.xor_false]
  · rw [headD, localD_restrict .noneLast v u, first rfl, middle rfl]
    simp only [arrowIndex, Bool.false_xor]
  · rw [headD, localD_restrict .middleFirstMiddle v u, localD_restrict .firstFirstMiddle v u, last rfl]
    simp only [arrowIndex, Bool.xor_false]
  · rw [headD, localD_restrict .lastOuter v u, localD_restrict .firstOuter v u, middle rfl]
    simp only [arrowIndex, Bool.false_xor]
  · rw [headD, localD_restrict .lastMiddleLast v u, localD_restrict .middleMiddleLast v u, first rfl]
    simp only [arrowIndex, Bool.false_xor]
  · rw [headD, localD_restrict .middleLastAll v u, localD_restrict .outerAll v u,
      localD_restrict .firstMiddleAll v u]
    rfl

/-- The full differential is the sum of the suffix and the listed local saddles. -/
theorem differential_split {s : Sector} (v : Vector (Node (i := i) (j := j) (w := w) side))
    (u : SectorState i j side w s) :
    differential v u.val = (headD v s u ^^ suffixD (v ∘ Subtype.val) u) := by
  have one : (0 : Fin (w.length+2)).succ = (1 : Fin (w.length+3)) := rfl
  have two : (0 : Fin (w.length+1)).succ.succ = (2 : Fin (w.length+3)) := rfl
  change sum (List.finRange (w.length+3)) (term v u.val) = _
  rw [List.finRange_succ, sum_cons, sum_map_eq, List.finRange_succ, sum_cons, sum_map_eq,
    List.finRange_succ, sum_cons, sum_map_eq, one, two, headD_terms]
  change (term v u.val 0 ^^ (term v u.val 1 ^^ (term v u.val 2 ^^
    suffixD (v ∘ Subtype.val) u))) = _
  simp only [Bool.xor_assoc]

/-- The individual local-entry coefficient equals the full differential
coefficient between those neighboring sectors. -/
theorem localD_basis (a : Arrow) (u : SectorState i j side w a.source)
    (v : SectorState i j side w a.target) :
    localD a (basis u) v = differential (basis u.val) v.val := by
  have sourceBit : u.val.bits (arrowIndex a) = false := u.rebuild ▸ (edge_bits a u.suffixBits).1
  have targetBit : v.val.bits (arrowIndex a) = true := v.rebuild ▸ (edge_bits a v.suffixBits).2
  rw [entry_at_of_bits (arrowIndex a) sourceBit targetBit]
  by_cases h : downFlag v.val (arrowIndex a) = true
  · simp only [localD, h, dite_true, Bool.true_and, basis]
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun eq => decide_eq_true (congrArg Subtype.val (of_decide_eq_true eq)),
      fun eq => decide_eq_true (Subtype.ext (of_decide_eq_true eq))⟩
  · simp [localD, h]

theorem localD_basis_true (a : Arrow) (u : SectorState i j side w a.source)
    (v : SectorState i j side w a.target) :
    localD a (basis u) v = true ↔
      ∃ h : downFlag v.val (arrowIndex a) = true, predecessor v h = u := by
  by_cases h : downFlag v.val (arrowIndex a) = true
  · simp [localD, h, basis, eq_comm]
  · simp [localD, h]

end Jones.Khovanov.BarNatanReidemeisterThree.SectorState
