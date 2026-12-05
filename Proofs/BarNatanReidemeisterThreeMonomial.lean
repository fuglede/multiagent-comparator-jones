import Proofs.BarNatanReidemeisterThreeTensor

/-! The monomial differential in the concrete Reidemeister III matrix. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree

open ConcreteCube SectorState
open ReidemeisterThreeSmoothing (Side Sector)
open Pivot (Above Vector zero Complex)
open BarNatanBasisChange (changeCube changeCube_involutive)
open BarNatanConjugation (monomialComplex monomial_filtered conjugates_differential)
open Jones.BarNatan.ReidemeisterThree (Model Core Cochains Grades Chart)

variable {n : Nat} {i j : Fin n} {w : BraidWord n}

private abbrev S (i j : Fin n) (side : Side) (w : BraidWord n) (s : Sector) := SectorState i j side w s

/-- The cancellation model after changing all components to the monomial basis. -/
noncomputable def monomialModel (i j : Fin n) (adjacent : i.val+1 = j.val) (side : Side) (w : BraidWord n) :=
  (diagonalModel i j adjacent side w).transport (tensorChart side i j w)

variable (adjacent : i.val+1 = j.val) (side : Side)

/-- The monomial Bar–Natan differential agrees with the model in monomial sector coordinates. -/
theorem monomialModel_read (v : Vector (State (word i j side w))) :
    (monomialModel i j adjacent side w).d (readMonomial adjacent side v) =
      readMonomial adjacent side ((monomialComplex (word i j side w)).d v) := by
  have chart := read_changeCube adjacent side (changeCube v)
  rw [changeCube_involutive] at chart
  rw [monomialModel, chart, Model.transport_d, diagonalModel_matrix, write_readDiagonal,
    ← read_changeCube, conjugates_differential]
  rfl

theorem monomialModel_square (v : Coordinates i j side w) :
    (monomialModel i j adjacent side w).d ((monomialModel i j adjacent side w).d v) = Cochains.zero :=
  (diagonalModel i j adjacent side w).transport_square (tensorChart side i j w)
    (diagonalModel_square i j adjacent side w) v

theorem monomialModel_filtered {q : Int} {v : Coordinates i j side w}
    (h : (sectorGrades i j side w).above q v) :
    (sectorGrades i j side w).above q ((monomialModel i j adjacent side w).d v) := by
  have support := writeMonomial_filtered adjacent side v h
  have above := readMonomial_above adjacent side _ (monomial_filtered support)
  rwa [← monomialModel_read adjacent side, read_writeMonomial] at above

/-- The right monomial model in the same ordinary state coordinates as the left model. -/
noncomputable def rightMonomialModel (i j : Fin n) (adjacent : i.val+1 = j.val) (w : BraidWord n) :=
  (monomialModel i j adjacent .bab w).transport (swapChart i j adjacent w)

/-- The retained monomial operators on the two sides differ only by the flip of the local shapes. -/
theorem monomialCore_swap :
    (rightMonomialModel i j adjacent w).toCore = (monomialModel i j adjacent .aba w).toCore.flip := by
  change ((diagonalCore i j adjacent .bab w).transport (tensorChart .bab i j w)).transport
      (swapChart i j adjacent w) = ((diagonalCore i j adjacent .aba w).transport (tensorChart .aba i j w)).flip
  rw [Core.transport_comp, tensor_swap, ← Core.transport_comp, diagonalCore_swap, Core.transport_flip]

private theorem move_above {other : Side} {s t : Sector} (m : OrdinaryMatch side s other t)
    (same : localHeight s = localHeight t) (v : Vector (S i j side w s)) (q k : Int) :
    Above (fun u : S i j other w t => u.val.bidegree.2 + k) q
      ((moveCoefficients i j adjacent w m).forward.map v) ↔
    Above (fun u : S i j side w s => u.val.bidegree.2 + k) q v := by
  have grade (u : S i j side w s) : (move adjacent m u).val.bidegree.2 = u.val.bidegree.2 := by
    have h := move_quantum adjacent m u
    rw [same] at h
    omega
  constructor
  · intro h u below
    have next : (move adjacent m u).val.bidegree.2 + k < q := by rwa [grade]
    have result := h (move adjacent m u) next
    change v (move adjacent m.reverse (move adjacent m u)) = false at result
    simpa only [move_reverse] using result
  · intro h u below
    apply h
    change (move adjacent m.reverse u).val.bidegree.2 + k < q
    rw [← grade, move_reverse]
    exact below

private theorem move_above_zero {other : Side} {s t : Sector} (m : OrdinaryMatch side s other t)
    (same : localHeight s = localHeight t) (v : Vector (S i j side w s)) (q : Int) :
    Above (fun u : S i j other w t => u.val.bidegree.2) q
      ((moveCoefficients i j adjacent w m).forward.map v) ↔
    Above (fun u : S i j side w s => u.val.bidegree.2) q v := by
  simpa only [Int.add_zero] using move_above adjacent side m same v q 0

/-- Reindexing the right model preserves every quantum filtration threshold. -/
theorem swap_above (v : Coordinates i j .bab w) (q : Int) :
    (sectorGrades i j .aba w).flip.above q ((swapChart i j adjacent w).map v) ↔
      (sectorGrades i j .bab w).above q v := by
  simp only [Grades.above, Grades.flip, sectorGrades, Chart.map, swapChart]
  refine and_congr (move_above_zero adjacent .bab (other := .aba) (s := .none) (t := .none) ⟨rfl,rfl,rfl⟩ rfl v.origin q) ?_
  refine and_congr (move_above_zero adjacent .bab (other := .aba) (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.first q) ?_
  refine and_congr (move_above_zero adjacent .bab (other := .aba) (s := .middle) (t := .first) ⟨rfl,rfl,rfl⟩ rfl v.middle q) ?_
  refine and_congr (move_above_zero adjacent .bab (other := .aba) (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.last q) ?_
  refine and_congr (move_above_zero adjacent .bab (other := .aba) (s := .firstMiddle) (t := .middleLast) ⟨rfl,rfl,rfl⟩ rfl v.firstMiddle q) ?_
  refine and_congr (move_above_zero adjacent .bab (other := .aba) (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.circleX q) ?_
  refine and_congr (move_above adjacent .bab (other := .aba) (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.circleOne q 2) ?_
  refine and_congr (move_above_zero adjacent .bab (other := .aba) (s := .middleLast) (t := .firstMiddle) ⟨rfl,rfl,rfl⟩ rfl v.middleLast q) ?_
  exact move_above adjacent .bab (other := .aba) (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.top q 2

theorem rightMonomialModel_square (v :
    Cochains (S i j .aba w .none) (S i j .aba w .middle) (S i j .aba w .first)
      (S i j .aba w .middleLast) (S i j .aba w .firstMiddle)) :
    (rightMonomialModel i j adjacent w).d ((rightMonomialModel i j adjacent w).d v) = Cochains.zero :=
  (monomialModel i j adjacent .bab w).transport_square (swapChart i j adjacent w)
    (monomialModel_square adjacent .bab) v

theorem rightMonomialModel_filtered {q : Int} {v :
    Cochains (S i j .aba w .none) (S i j .aba w .middle) (S i j .aba w .first)
      (S i j .aba w .middleLast) (S i j .aba w .firstMiddle)}
    (h : (sectorGrades i j .aba w).flip.above q v) :
    (sectorGrades i j .aba w).flip.above q ((rightMonomialModel i j adjacent w).d v) := by
  let e := swapChart i j adjacent w
  have orig : (sectorGrades i j .bab w).above q (e.reverse.map v) :=
    (swap_above adjacent (e.reverse.map v) q).mp (by rwa [e.map_reverse])
  have next := (swap_above adjacent _ q).mpr (monomialModel_filtered adjacent .bab orig)
  have differential := (monomialModel i j adjacent .bab w).transport_d e (e.reverse.map v)
  rw [e.map_reverse] at differential
  change (sectorGrades i j .aba w).flip.above q (((monomialModel i j adjacent .bab w).transport e).d v)
  rwa [differential]

end Jones.Khovanov.BarNatanReidemeisterThree
