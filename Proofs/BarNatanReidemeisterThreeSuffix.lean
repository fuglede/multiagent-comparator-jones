import Proofs.BarNatanReidemeisterThreeStates

/-! The local charts intertwine every suffix crossing. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree.SectorState

open ConcreteCube ComponentGraph ResolutionComponents
open BarNatanColoring (free free_iff_all_equal coloring_iff_rows)
open BarNatan (setState setState_color setState_bits_at setState_bits_other downFlag)
open Linearization (sum sum_congr)
open Pivot (Vector)
open ReidemeisterThreeSmoothing (Side Sector)

variable {n : Nat} {i j : Fin n} {w : BraidWord n} {side other : Side} {s t : Sector}

/-- The suffix crossing at index `k` in the prefixed cube. -/
def suffixIndex (k : Fin w.length) : Fin (word i j side w).length := k.succ.succ.succ

private theorem suffixIndex_ge (k : Fin w.length) : 3 ≤ (suffixIndex (i := i) (j := j) (side := side) k).val := by
  simp [suffixIndex, Fin.succ]

private theorem sector_setSuffix (u : SectorState i j side w s) (k : Fin w.length) (b : Bool) :
    sectorOf (setState u.val (suffixIndex k) b).bits = s := by
  have high := suffixIndex_ge (i := i) (j := j) (side := side) k
  have h0 : (0 : Fin (word i j side w).length) ≠ suffixIndex k := by
    intro eq
    have e := congrArg Fin.val eq
    change 0 = (suffixIndex k : Fin (word i j side w).length).val at e
    omega
  have h1 : (1 : Fin (word i j side w).length) ≠ suffixIndex k := by
    intro eq
    have e := congrArg Fin.val eq
    change 1 = (suffixIndex k : Fin (word i j side w).length).val at e
    omega
  have h2 : (2 : Fin (word i j side w).length) ≠ suffixIndex k := by
    intro eq
    have e := congrArg Fin.val eq
    change 2 = (suffixIndex k : Fin (word i j side w).length).val at e
    omega
  change _ = s
  simpa only [sectorOf, setState_bits_other _ _ h0, setState_bits_other _ _ h1, setState_bits_other _ _ h2]
    using u.property

/-- Updating a suffix bit keeps the local resolution sector fixed. -/
def setSuffix (u : SectorState i j side w s) (k : Fin w.length) (b : Bool) : SectorState i j side w s :=
  ⟨setState u.val (suffixIndex k) b, sector_setSuffix u k b⟩

@[simp] theorem setSuffix_color (u : SectorState i j side w s) (k : Fin w.length) (b : Bool) :
    (setSuffix u k b).val.color = u.val.color := setState_color _ _ _

private theorem suffixBits_setSuffix (u : SectorState i j side w s) (k : Fin w.length) (b : Bool)
    (l : Fin w.length) :
    (setSuffix u k b).suffixBits l =
      if l = k ∧ free (word i j side w) u.val.color (suffixIndex k) = true then b else u.suffixBits l := by
  change (setState u.val (suffixIndex k) b).bits (suffixIndex l) = _
  by_cases same : l = k
  · subst l
    by_cases allowed : free (word i j side w) u.val.color (suffixIndex k) = true
    · simp [allowed, setState_bits_at _ _ _ allowed]
    · rw [show setState u.val (suffixIndex k) b = u.val from dite_eq_right allowed]
      simp only [allowed]
      rfl
  · have ne : (suffixIndex l : Fin (word i j side w).length) ≠ suffixIndex k := by
      intro eq
      apply same
      apply Fin.ext
      have values := congrArg Fin.val eq
      simp only [suffixIndex, Fin.val_succ] at values
      omega
    rw [setState_bits_other _ _ ne]
    simp [same, suffixBits, suffixIndex, tailBits]

private theorem suffix_col_test (u : SectorState i j side w s) (k : Fin w.length) :
    free (word i j side w) u.val.color (suffixIndex k) = true ↔
      u.val.color (k.val+3,w[k.val].index.val) =
        u.val.color (k.val+4,w[k.val].index.val+1) := by
  have accepts := ((coloring_iff_rows _ _ _).mp u.val.colored).2 (suffixIndex k)
  exact free_iff_all_equal _ _ _ accepts

/-- The suffix freeness test only reads suffix colors. -/
theorem suffix_free_of_exterior {u : SectorState i j side w s} {v : SectorState i j other w t}
    (agree : ∀ x ∈ closedVertices n (w.length+3), 3 ≤ x.1 → u.val.color x = v.val.color x)
    (k : Fin w.length) :
    free (word i j side w) u.val.color (suffixIndex k) =
      free (word i j other w) v.val.color (suffixIndex k) := by
  have h := k.isLt
  have col := w[k.val].index.isLt
  have x : (k.val+3,w[k.val].index.val) ∈ closedVertices n (w.length+3) :=
    mem_closedVertices.mpr ⟨by omega,by omega⟩
  have y : (k.val+4,w[k.val].index.val+1) ∈ closedVertices n (w.length+3) :=
    mem_closedVertices.mpr ⟨by omega,by omega⟩
  apply Bool.eq_iff_iff.mpr
  rw [suffix_col_test u, suffix_col_test v, agree _ x (by omega), agree _ y (by omega)]

private theorem setSuffix_agree {u : SectorState i j side w s} {v : SectorState i j other w t}
    (same : u.suffixBits = v.suffixBits)
    (agree : ∀ x ∈ closedVertices n (w.length+3), 3 ≤ x.1 → u.val.color x = v.val.color x)
    (k : Fin w.length) (b : Bool) :
    (setSuffix u k b).suffixBits = (setSuffix v k b).suffixBits := by
  funext l
  rw [suffixBits_setSuffix, suffixBits_setSuffix, suffix_free_of_exterior agree k, same]

variable (adjacent : i.val+1 = j.val)

/-- The circle-free chart commutes with every permitted suffix update. -/
theorem move_setSuffix (m : OrdinaryMatch side s other t) (u : SectorState i j side w s)
    (k : Fin w.length) (b : Bool) :
    move adjacent m (setSuffix u k b) = setSuffix (move adjacent m u) k b := by
  apply ext_exterior adjacent m.target
  · rw [move_suffixBits]
    exact setSuffix_agree (move_suffixBits adjacent m u).symm
      (fun x hx row => (move_exterior adjacent m u hx (.inr row)).symm) k b
  · intro x hx row
    rw [move_exterior adjacent m _ hx row, setSuffix_color, setSuffix_color,
      move_exterior adjacent m u hx row]

include adjacent in
private theorem outer_ext {u v : SectorState i j side w .outer}
    (same : u.suffixBits = v.suffixBits)
    (agree : ∀ x ∈ closedVertices n (w.length+3), x.1 = 0 ∨ 3 ≤ x.1 → u.val.color x = v.val.color x)
    (extra : circleLabel side u = circleLabel side v) : u = v := by
  have hu := with_withoutCircle adjacent side u
  have hv := with_withoutCircle adjacent side v
  have exterior (x : Vertex) (hx : x ∈ closedVertices n (w.length+3)) (row : x.1 = 0 ∨ 3 ≤ x.1) :
      (withoutCircle adjacent side u).val.color x = (withoutCircle adjacent side v).val.color x := by
    rw [← withCircle_exterior adjacent side _ (circleLabel side u) hx row, hu,
      ← withCircle_exterior adjacent side _ (circleLabel side v) hx row, hv]
    exact agree x hx row
  have reduced : withoutCircle adjacent side u = withoutCircle adjacent side v :=
    ext_exterior adjacent rfl (by simpa only [withoutCircle_suffixBits] using same) exterior
  calc
    u = withCircle adjacent side (withoutCircle adjacent side u) (circleLabel side u) := hu.symm
    _ = withCircle adjacent side (withoutCircle adjacent side v) (circleLabel side v) :=
      by rw [reduced, extra]
    _ = v := hv

/-- The circle chart commutes with suffix updates and keeps the independent label. -/
theorem withCircle_setSuffix (u : SectorState i j side w .first) (label : Bool) (k : Fin w.length) (b : Bool) :
    withCircle adjacent side (setSuffix u k b) label = setSuffix (withCircle adjacent side u label) k b := by
  apply outer_ext adjacent
  · rw [withCircle_suffixBits]
    exact setSuffix_agree (withCircle_suffixBits adjacent side u label).symm
      (fun x hx row => (withCircle_exterior adjacent side u label hx (.inr row)).symm) k b
  · intro x hx row
    rw [withCircle_exterior adjacent side _ label hx row, setSuffix_color, setSuffix_color,
      withCircle_exterior adjacent side u label hx row]
  · change circleLabel side (withCircle adjacent side (setSuffix u k b) label) = _
    rw [withCircle_label]
    change label = (setSuffix (withCircle adjacent side u label) k b).val.color _
    rw [setSuffix_color]
    exact (withCircle_label adjacent side u label).symm

/-- The part of the idempotent differential that changes only suffix bits. -/
def suffixD (v : Vector (SectorState i j side w s)) (u : SectorState i j side w s) : Bool :=
  sum (List.finRange w.length) fun k => downFlag u.val (suffixIndex k) && v (setSuffix u k false)

private theorem suffix_flag {u : SectorState i j side w s} {v : SectorState i j other w t}
    (same : u.suffixBits = v.suffixBits)
    (agree : ∀ x ∈ closedVertices n (w.length+3), 3 ≤ x.1 → u.val.color x = v.val.color x)
    (k : Fin w.length) : downFlag u.val (suffixIndex k) = downFlag v.val (suffixIndex k) := by
  unfold downFlag
  rw [suffix_free_of_exterior agree k, show u.val.bits (suffixIndex k) = v.val.bits (suffixIndex k)
    from congrFun same k]

/-- Pulling a cochain through the circle-free chart commutes with the suffix differential. -/
theorem suffixD_move (m : OrdinaryMatch side s other t) (v : Vector (SectorState i j other w t))
    (u : SectorState i j side w s) :
    suffixD (v ∘ move adjacent m) u = suffixD v (move adjacent m u) := by
  unfold suffixD
  apply sum_congr
  intro k _
  rw [suffix_flag (move_suffixBits adjacent m u).symm
    (fun x hx row => (move_exterior adjacent m u hx (.inr row)).symm) k,
    Function.comp_apply, move_setSuffix adjacent m]

/-- The two idempotent label slices share the same suffix differential. -/
theorem suffixD_withCircle (v : Vector (SectorState i j side w .outer)) (label : Bool)
    (u : SectorState i j side w .first) :
    suffixD (fun z => v (withCircle adjacent side z label)) u =
      suffixD v (withCircle adjacent side u label) := by
  unfold suffixD
  apply sum_congr
  intro k _
  dsimp only
  rw [suffix_flag (withCircle_suffixBits adjacent side u label).symm
    (fun x hx row => (withCircle_exterior adjacent side u label hx (.inr row)).symm) k,
    withCircle_setSuffix adjacent]

end Jones.Khovanov.BarNatanReidemeisterThree.SectorState
