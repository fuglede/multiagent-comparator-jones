import Proofs.BarNatanReidemeisterThreeDecomposition
import Proofs.BarNatanReidemeisterThreeCircleEdges

/-! The two split maps into X and the merge from 1 act on arbitrary cochains. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree.SectorState

open Classical ComponentGraph ConcreteCube ResolutionComponents
open BarNatan (downFlag)
open Pivot (Vector basis)
open ReidemeisterThreeSmoothing (Side Arrow firstGap)

variable {n : Nat} {i j : Fin n} {w : BraidWord n} {side : Side}

private theorem localD_of_selection {a : Arrow} {u : SectorState i j side w a.target}
    (read : SectorState i j side w a.source)
    (same : read.suffixBits = u.suffixBits) (selected : Bool)
    (entries : ∀ p : SectorState i j side w a.source, p.suffixBits = u.suffixBits →
      (localD a (basis p) u = true ↔ p = read ∧ selected = true))
    (v : Vector (SectorState i j side w a.source)) :
    localD a v u = (selected && v read) := by
  by_cases good : selected = true
  · obtain ⟨h, rfl⟩ := (localD_basis_true a read u).mp ((entries read same).mpr ⟨rfl,good⟩)
    simp [localD, h, good]
  · have no : ¬ downFlag u.val (arrowIndex a) = true := by
      intro h
      let p := predecessor u h
      have someEntry := (localD_basis_true a p u).mpr ⟨h,rfl⟩
      exact good ((entries p (predecessor_suffixBits u h)).mp someEntry).2
    simp [localD, no, Bool.eq_false_iff.mpr good]

private theorem localD_value {a : Arrow} {u : SectorState i j side w a.target}
    {p : SectorState i j side w a.source}
    (v : Vector (SectorState i j side w a.source)) (h : downFlag u.val (arrowIndex a) = true)
    (eq : predecessor u h = p) : localD a v u = v p := by
  simp only [localD, h, dite_true]
  exact congrArg v eq

variable (adjacent : i.val+1 = j.val) (side : Side)

private theorem first_split_selected (v : Vector (SectorState i j side w .first))
    (u : SectorState i j side w .first) (label : Bool) :
    localD .firstOuter v (withCircle adjacent side u label) =
      (decide (label = u.val.color (3, i.val+(firstGap side).val)) && v u) := by
  refine localD_of_selection (a := .firstOuter) u (withCircle_suffixBits adjacent side u label).symm _ (fun p tail => ?_) v
  have same := tail.trans (withCircle_suffixBits adjacent side u label)
  have compare := localD_basis .firstOuter p (withCircle adjacent side u label)
  refine (Iff.of_eq (congrArg (· = true) compare)).trans ((first_split_entry adjacent side same label).trans ?_)
  constructor
  · rintro ⟨rfl,e⟩
    exact ⟨rfl, decide_eq_true e⟩
  · rintro ⟨rfl,e⟩
    exact ⟨rfl, of_decide_eq_true e⟩

private theorem last_split_selected (v : Vector (SectorState i j side w .last))
    (u : SectorState i j side w .first) (label : Bool) :
    localD .lastOuter v (withCircle adjacent side u label) =
      (decide (label = (move adjacent (firstLastMatch side) u).val.color (0, i.val+(firstGap side).val)) &&
        v (move adjacent (firstLastMatch side) u)) := by
  let m := firstLastMatch side
  have tails : (move adjacent m u).suffixBits = (withCircle adjacent side u label).suffixBits :=
    (move_suffixBits adjacent m u).trans (withCircle_suffixBits adjacent side u label).symm
  refine localD_of_selection (a := .lastOuter) (u := withCircle adjacent side u label)
    (move adjacent m u) tails _ (fun p tail => ?_) v
  let back := move adjacent m.reverse p
  have backP : move adjacent m back = p := move_reverse adjacent m.reverse p
  have same : back.suffixBits = u.suffixBits := (move_suffixBits adjacent m.reverse p).trans
    (tail.trans (withCircle_suffixBits adjacent side u label))
  have transport := congrArg (fun z : SectorState i j side w .last =>
    localD .lastOuter (basis z) (withCircle adjacent side u label)) backP.symm
  have compare := transport.trans (localD_basis .lastOuter (move adjacent m back) (withCircle adjacent side u label))
  refine (Iff.of_eq (congrArg (· = true) compare)).trans ((last_split_entry adjacent side same label).trans ?_)
  constructor
  · rintro ⟨eq,e⟩
    exact ⟨backP.symm.trans (congrArg (move adjacent m) eq), decide_eq_true (by simpa only [eq] using e)⟩
  · rintro ⟨eq,e⟩
    have q : back = u := (congrArg (move adjacent m.reverse) eq).trans (move_reverse adjacent m u)
    exact ⟨q, (of_decide_eq_true e).trans (congrArg (fun z : SectorState i j side w .first =>
      (move adjacent m z).val.color (0,i.val+(firstGap side).val)) q.symm)⟩

/-- After changing the circle label to the monomial basis, the first
split has the identity as its X coefficient map. -/
theorem first_splitD_X (v : Vector (SectorState i j side w .first)) (u : SectorState i j side w .first) :
    (localD .firstOuter v (withCircle adjacent side u false) ^^
      localD .firstOuter v (withCircle adjacent side u true)) = v u := by
  rw [first_split_selected adjacent side, first_split_selected adjacent side]
  cases u.val.color (3,i.val+(firstGap side).val) <;> simp

/-- The last split gives the same identity after transporting its source. -/
theorem last_splitD_X (v : Vector (SectorState i j side w .last)) (u : SectorState i j side w .first) :
    (localD .lastOuter v (withCircle adjacent side u false) ^^
      localD .lastOuter v (withCircle adjacent side u true)) = v (move adjacent (firstLastMatch side) u) := by
  rw [last_split_selected adjacent side, last_split_selected adjacent side]
  cases (move adjacent (firstLastMatch side) u).val.color (0,i.val+(firstGap side).val) <;> simp

/-- The monomial 1 input duplicates the ordinary coefficient into both
idempotent slices. Its merge map is the identity. -/
theorem mergeD_one (v : Vector (SectorState i j side w .first)) (u : SectorState i j side w .first) :
    localD (i := i) (j := j) (w := w) (side := side) .outerAll
      (fun z => v (withoutCircle adjacent side z)) (move adjacent (firstAllMatch side) u) = v u := by
  let point := (0, i.val + if side = .aba then 2 else 0)
  have onGrid : point ∈ closedVertices n (word i j side w).length := by
    refine mem_closedVertices.mpr ⟨Nat.zero_le _,?_⟩
    have jBound := j.isLt
    cases side <;> simp [point] <;> omega
  let label := u.val.color point
  have entry := (circle_merge_entry adjacent side (u := u) (v := u) rfl label).mpr
    ⟨rfl, (withCircle_exterior adjacent side u label onGrid (.inl rfl)).symm⟩
  have present := (localD_basis .outerAll (withCircle adjacent side u label)
    (move adjacent (firstAllMatch side) u)).trans entry
  obtain ⟨h, eq⟩ := (localD_basis_true .outerAll (withCircle adjacent side u label)
    (move adjacent (firstAllMatch side) u)).mp present
  let src : SectorState i j side w .outer := withCircle adjacent side u label
  let dst : SectorState i j side w .all := move adjacent (firstAllMatch side) u
  let f : Vector (SectorState i j side w .outer) := fun z => v (withoutCircle adjacent side z)
  have read := @localD_value n i j w side .outerAll dst src f h eq
  have undo : f src = v u := congrArg v (without_withCircle adjacent side u label)
  exact read.trans undo

end Jones.Khovanov.BarNatanReidemeisterThree.SectorState
