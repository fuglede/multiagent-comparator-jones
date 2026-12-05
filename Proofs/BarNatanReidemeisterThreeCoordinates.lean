import Proofs.BarNatanReidemeisterThreeCircleEdges
import Proofs.BarNatanReidemeisterThreeReduction

/-! The sector vector coordinates, with the independent circle in the monomial basis. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree

open ConcreteCube SectorState
open ReidemeisterThreeSmoothing (Side Sector)
open Jones.BarNatan.ReidemeisterThree (Cochains)
open Pivot (Vector zero)

variable {n : Nat} {i j : Fin n} {w : BraidWord n} (adjacent : i.val+1 = j.val) (side : Side)

/-- Sector coefficients indexed using the first single smoothing for all
sectors with its boundary matching. -/
abbrev Coordinates (i j : Fin n) (side : Side) (w : BraidWord n) :=
  Cochains (SectorState i j side w .none) (SectorState i j side w .first) (SectorState i j side w .middle)
    (SectorState i j side w .firstMiddle) (SectorState i j side w .middleLast)

/-- Read each sector and change the circle label to the monomial basis. -/
noncomputable def readDiagonal (v : Vector (State (word i j side w))) : Coordinates i j side w :=
  ⟨v ∘ Subtype.val, v ∘ Subtype.val, v ∘ Subtype.val,
    fun u => v (move adjacent (firstLastMatch side) u).val,
    v ∘ Subtype.val,
    fun u => v (withCircle adjacent side u false).val ^^ v (withCircle adjacent side u true).val,
    fun u => v (withCircle adjacent side u false).val,
    v ∘ Subtype.val,
    fun u => v (move adjacent (firstAllMatch side) u).val⟩

/-- Write one sector in the idempotent basis, inserting the free circle where needed. -/
noncomputable def writeDiagonalSector (v : Coordinates i j side w) : (s : Sector) →
    Vector (SectorState i j side w s)
  | .none => v.origin
  | .first => v.first
  | .middle => v.middle
  | .last => fun u => v.last (move adjacent (firstLastMatch side).reverse u)
  | .firstMiddle => v.firstMiddle
  | .outer => fun u => v.circleOne (withoutCircle adjacent side u) ^^
      (circleLabel side u && v.circleX (withoutCircle adjacent side u))
  | .middleLast => v.middleLast
  | .all => fun u => v.top (move adjacent (firstAllMatch side).reverse u)

/-- Assemble the sectors and change the circle coefficient back to the idempotent basis. -/
noncomputable def writeDiagonal (v : Coordinates i j side w) : Vector (State (word i j side w)) :=
  fun u => writeDiagonalSector adjacent side v (sectorOf u.bits) ⟨u,rfl⟩

@[simp] theorem writeDiagonal_at (v : Coordinates i j side w) {s : Sector}
    (u : SectorState i j side w s) :
    writeDiagonal adjacent side v u.val = writeDiagonalSector adjacent side v s u := by
  obtain ⟨u, h⟩ := u
  subst s
  rfl

@[simp] theorem writeDiagonal_withCircle (v : Coordinates i j side w) (u : SectorState i j side w .first)
    (label : Bool) : writeDiagonal adjacent side v (withCircle adjacent side u label).val =
      (v.circleOne u ^^ (label && v.circleX u)) := by
  simp only [writeDiagonal_at, writeDiagonalSector, without_withCircle, withCircle_label]

@[simp] theorem writeDiagonal_last (v : Coordinates i j side w) (u : SectorState i j side w .first) :
    writeDiagonal adjacent side v (move adjacent (firstLastMatch side) u).val = v.last u := by
  simp only [writeDiagonal_at, writeDiagonalSector, move_reverse]

@[simp] theorem writeDiagonal_top (v : Coordinates i j side w) (u : SectorState i j side w .first) :
    writeDiagonal adjacent side v (move adjacent (firstAllMatch side) u).val = v.top u := by
  simp only [writeDiagonal_at, writeDiagonalSector, move_reverse]

@[simp] theorem read_writeDiagonal (v : Coordinates i j side w) :
    readDiagonal adjacent side (writeDiagonal adjacent side v) = v := by
  apply Cochains.ext
  all_goals
    funext u
    simp [readDiagonal, writeDiagonalSector]

@[simp] theorem write_readDiagonal (v : Vector (State (word i j side w))) :
    writeDiagonal adjacent side (readDiagonal adjacent side v) = v := by
  have every (s : Sector) (z : SectorState i j side w s) :
      writeDiagonalSector adjacent side (readDiagonal adjacent side v) s z = v z.val := by
    cases s
    · rfl
    · rfl
    · rfl
    · exact congrArg (fun x : SectorState i j side w .last => v x.val)
        (move_reverse adjacent (firstLastMatch side).reverse z)
    · rfl
    · change (v (withCircle adjacent side (withoutCircle adjacent side z) false).val ^^
        (circleLabel side z && (v (withCircle adjacent side (withoutCircle adjacent side z) false).val ^^
          v (withCircle adjacent side (withoutCircle adjacent side z) true).val))) = v z.val
      have roundtrip := with_withoutCircle adjacent side z
      cases lab : circleLabel side z
      · simp [lab] at roundtrip ⊢
        exact congrArg (fun x : SectorState i j side w .outer => v x.val) roundtrip
      · simp [lab] at roundtrip ⊢
        exact congrArg (fun x : SectorState i j side w .outer => v x.val) roundtrip
    · rfl
    · exact congrArg (fun x : SectorState i j side w .all => v x.val)
        (move_reverse adjacent (firstAllMatch side).reverse z)
  funext u
  exact every (sectorOf u.bits) ⟨u,rfl⟩

@[simp] theorem readDiagonal_zero : readDiagonal (i := i) (j := j) (w := w) adjacent side zero = Cochains.zero := rfl

/-- Record the coefficients of a monomial cochain in sector coordinates. -/
noncomputable def readMonomial (v : Vector (State (word i j side w))) : Coordinates i j side w :=
  { readDiagonal adjacent side v with circleX := fun u => v (withCircle adjacent side u true).val }

/-- Assemble monomial sector coefficients. -/
noncomputable def writeMonomialSector (v : Coordinates i j side w) : (s : Sector) →
    Vector (SectorState i j side w s)
  | .outer => fun u => if circleLabel side u then v.circleX (withoutCircle adjacent side u)
      else v.circleOne (withoutCircle adjacent side u)
  | s => writeDiagonalSector adjacent side v s

noncomputable def writeMonomial (v : Coordinates i j side w) : Vector (State (word i j side w)) :=
  fun u => writeMonomialSector adjacent side v (sectorOf u.bits) ⟨u,rfl⟩

@[simp] theorem writeMonomial_at (v : Coordinates i j side w) {s : Sector}
    (u : SectorState i j side w s) :
    writeMonomial adjacent side v u.val = writeMonomialSector adjacent side v s u := by
  obtain ⟨u, h⟩ := u
  subst s
  rfl

@[simp] theorem writeMonomial_withCircle (v : Coordinates i j side w) (u : SectorState i j side w .first)
    (label : Bool) : writeMonomial adjacent side v (withCircle adjacent side u label).val =
      (if label then v.circleX u else v.circleOne u) := by
  simp only [writeMonomial_at, writeMonomialSector, without_withCircle, withCircle_label]

@[simp] theorem read_writeMonomial (v : Coordinates i j side w) :
    readMonomial adjacent side (writeMonomial adjacent side v) = v := by
  apply Cochains.ext
  all_goals
    funext u
    simp [readMonomial, readDiagonal, writeMonomialSector, writeDiagonalSector]

@[simp] theorem write_readMonomial (v : Vector (State (word i j side w))) :
    writeMonomial adjacent side (readMonomial adjacent side v) = v := by
  have every (s : Sector) (z : SectorState i j side w s) :
      writeMonomialSector adjacent side (readMonomial adjacent side v) s z = v z.val := by
    cases s
    · rfl
    · rfl
    · rfl
    · exact congrArg (fun x : SectorState i j side w .last => v x.val)
        (move_reverse adjacent (firstLastMatch side).reverse z)
    · rfl
    · have roundtrip := with_withoutCircle adjacent side z
      cases h : circleLabel side z <;>
        simpa [writeMonomialSector, readMonomial, readDiagonal, h]
          using congrArg (fun x : SectorState i j side w .outer => v x.val) roundtrip
    · rfl
    · exact congrArg (fun x : SectorState i j side w .all => v x.val)
        (move_reverse adjacent (firstAllMatch side).reverse z)
  funext u
  exact every (sectorOf u.bits) ⟨u,rfl⟩

open Jones.BarNatan.ReidemeisterThree (Grades)
open BarNatanConjugation (quantumFiltered)

/-- The five degrees that determine the filtration in the monomial charts. -/
def sectorGrades (i j : Fin n) (side : Side) (w : BraidWord n) :
    Grades (SectorState i j side w .none) (SectorState i j side w .first)
      (SectorState i j side w .middle) (SectorState i j side w .firstMiddle)
      (SectorState i j side w .middleLast) :=
  ⟨fun u => u.val.bidegree.2, fun u => u.val.bidegree.2, fun u => u.val.bidegree.2,
    fun u => u.val.bidegree.2, fun u => u.val.bidegree.2⟩

private theorem last_grade (u : SectorState i j side w .first) :
    (move adjacent (firstLastMatch side) u).val.bidegree.2 = u.val.bidegree.2 := by
  have h := move_quantum adjacent (firstLastMatch side) u
  simp [localHeight] at h
  exact h

private theorem top_grade (u : SectorState i j side w .first) :
    (move adjacent (firstAllMatch side) u).val.bidegree.2 = u.val.bidegree.2 + 2 := by
  have h := move_quantum adjacent (firstAllMatch side) u
  simp only [localHeight] at h
  omega

/-- Reading a filtered monomial cochain gives the grading used by the abstract model. -/
theorem readMonomial_above (v : Vector (State (word i j side w))) {q : Int}
    (h : quantumFiltered q v) : (sectorGrades i j side w).above q (readMonomial adjacent side v) := by
  refine ⟨fun u deg => h u.val deg, fun u deg => h u.val deg, fun u deg => h u.val deg, ?_,
    fun u deg => h u.val deg, ?_, ?_, fun u deg => h u.val deg, ?_⟩
  · intro u deg
    exact h _ ((last_grade adjacent side u).symm ▸ deg)
  · intro u deg
    apply h
    simpa [withCircle_quantum, sectorGrades] using deg
  · intro u deg
    apply h
    simpa [withCircle_quantum, sectorGrades, Grades.shiftedFirst] using deg
  · intro u deg
    exact h _ ((top_grade adjacent side u).symm ▸ deg)

theorem writeMonomial_filtered (v : Coordinates i j side w) {q : Int}
    (h : (sectorGrades i j side w).above q v) : quantumFiltered q (writeMonomial adjacent side v) := by
  obtain ⟨h0, ha, hb, hl, hp, hx, h1, hr, ht⟩ := h
  have every (s : Sector) (u : SectorState i j side w s) (lt : u.val.bidegree.2 < q) :
      writeMonomialSector adjacent side v s u = false := by
    cases s
    · exact h0 u lt
    · exact ha u lt
    · exact hb u lt
    · have deg := last_grade adjacent side (move adjacent (firstLastMatch side).reverse u)
      rw [move_reverse] at deg
      apply hl
      change (move adjacent (firstLastMatch side).reverse u).val.bidegree.2 < q
      rwa [← deg]
    · exact hp u lt
    · let c := withoutCircle adjacent side u
      have deg := withCircle_quantum adjacent side c (circleLabel side u)
      rw [with_withoutCircle] at deg
      cases label : circleLabel side u
      · change (if circleLabel side u then _ else _) = _
        rw [label]
        apply h1
        change c.val.bidegree.2 + 2 < q
        simp [label] at deg
        rwa [← deg]
      · change (if circleLabel side u then _ else _) = _
        rw [label]
        apply hx
        change c.val.bidegree.2 < q
        simp [label] at deg
        rwa [← deg]
    · exact hr u lt
    · have deg := top_grade adjacent side (move adjacent (firstAllMatch side).reverse u)
      rw [move_reverse] at deg
      apply ht
      change (move adjacent (firstAllMatch side).reverse u).val.bidegree.2 + 2 < q
      rwa [← deg]
  intro u lt
  exact every (sectorOf u.bits) ⟨u,rfl⟩ lt

theorem readMonomial_above_iff (v : Vector (State (word i j side w))) (q : Int) :
    (sectorGrades i j side w).above q (readMonomial adjacent side v) ↔ quantumFiltered q v := by
  refine ⟨fun h => ?_, readMonomial_above adjacent side v⟩
  simpa only [write_readMonomial] using writeMonomial_filtered adjacent side _ h

end Jones.Khovanov.BarNatanReidemeisterThree
