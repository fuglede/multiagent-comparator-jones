import Proofs.BarNatanReidemeisterThreeCoordinates
import Proofs.BarNatanReidemeisterThreeCircleLocalD
import Proofs.BarNatanReidemeisterThreeTransport

/-! The concrete idempotent differential in the independent-circle coordinates. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree

open ConcreteCube SectorState
open ReidemeisterThreeSmoothing (Side Sector Arrow circles)
open Jones.BarNatan.ReidemeisterThree (Linear LinearEquiv Chart Core Cochains Model)
open Pivot (Vector add zero)
open Linearization (sum_false sum_xor sum_congr)
open Jones.Khovanov.BarNatan (differential)

variable {n : Nat} {i j : Fin n} {w : BraidWord n} {side : Side}

private abbrev S (i j : Fin n) (side : Side) (w : BraidWord n) (s : Sector) := SectorState i j side w s

private def pull {a b : Type} (f : b → a) : Linear a b where
  map v := v ∘ f
  map_zero := rfl
  map_add _ _ := rfl

private def mask {a : Type} (f : a → Bool) : Linear a a where
  map v x := f x && v x
  map_zero := by funext x; simp [zero]
  map_add u v := by funext x; simp [add, Bool.and_xor_distrib_left]

private def compose {a b c : Type} (f : Linear b c) (g : Linear a b) : Linear a c where
  map v := f.map (g.map v)
  map_zero := by simp
  map_add u v := by simp

theorem suffixD_add {s : Sector} (v z : Vector (S i j side w s)) :
    suffixD (add v z) = add (suffixD v) (suffixD z) := by
  funext u
  unfold suffixD
  change _ = (Linearization.sum _ _ ^^ Linearization.sum _ _)
  rw [← sum_xor]
  apply sum_congr
  intro k _
  exact Bool.and_xor_distrib_left _ _ _

private def suffixLinear (s : Sector) : Linear (S i j side w s) (S i j side w s) where
  map := suffixD
  map_zero := by
    funext u
    calc
      suffixD zero u = Linearization.sum (List.finRange w.length) (fun _ => false) := by
        apply sum_congr
        intro k _
        simp [zero]
      _ = zero u := sum_false _
  map_add := suffixD_add

theorem localD_add (a : Arrow) (v z : Vector (S i j side w a.source)) :
    localD a (add v z) = add (localD a v) (localD a z) := by
  funext u
  by_cases h : BarNatan.downFlag u.val (arrowIndex a) = true <;> simp [localD, h, add]

private def saddleLinear (a : Arrow) : Linear (S i j side w a.source) (S i j side w a.target) where
  map := localD a
  map_zero := by funext u; simp [localD, zero]
  map_add := localD_add a

variable (i j : Fin n) (adjacent : i.val+1 = j.val) (side : Side) (w : BraidWord n)

private noncomputable def lastSaddle (a : Arrow) (source : a.source = .last) :
    Linear (S i j side w .first) (S i j side w a.target) :=
  compose (saddleLinear a) (pull (fun u => move adjacent (firstLastMatch side).reverse
    (show S i j side w .last from source ▸ u)))

/-- The suffix and the surviving saddle maps in idempotent ordinary coordinates. -/
noncomputable def diagonalCore :
    Core (S i j side w .none) (S i j side w .first) (S i j side w .middle)
      (S i j side w .firstMiddle) (S i j side w .middleLast) where
  dOrigin := suffixLinear .none
  dFirst := suffixLinear .first
  dMiddle := suffixLinear .middle
  dFirstMiddle := suffixLinear .firstMiddle
  dMiddleLast := suffixLinear .middleLast
  originFirst := saddleLinear .noneFirst
  originMiddle := saddleLinear .noneMiddle
  firstFirstMiddle := saddleLinear .firstFirstMiddle
  middleFirstMiddle := saddleLinear .middleFirstMiddle
  firstMiddleLast := lastSaddle i j adjacent side w .lastMiddleLast rfl
  middleMiddleLast := saddleLinear .middleMiddleLast

/-- After changing the extra circle basis, the local differential has the
two identities appearing in the abstract cancellation model. -/
noncomputable def diagonalModel :
    Model (S i j side w .none) (S i j side w .first) (S i j side w .middle)
      (S i j side w .firstMiddle) (S i j side w .middleLast) where
  toCore := diagonalCore i j adjacent side w
  firstCircleOne := compose (pull (fun u => withCircle adjacent side u false)) (saddleLinear .firstOuter)
  lastCircleOne := compose (pull (fun u => withCircle adjacent side u false))
    (lastSaddle i j adjacent side w .lastOuter rfl)
  firstMiddleTop := compose (pull (move adjacent (firstAllMatch side))) (saddleLinear .firstMiddleAll)
  circleXTop := compose (pull (move adjacent (firstAllMatch side))) (compose (saddleLinear .outerAll)
    (compose (mask (circleLabel side)) (pull (withoutCircle adjacent side))))
  middleLastTop := compose (pull (move adjacent (firstAllMatch side))) (saddleLinear .middleLastAll)

private theorem restrict_write (v : Coordinates i j side w) (s : Sector) :
    (writeDiagonal adjacent side v ∘ (Subtype.val : S i j side w s → State (word i j side w))) =
      writeDiagonalSector adjacent side v s := by
  funext u
  exact writeDiagonal_at adjacent side v u

private theorem circle_read (v : Coordinates i j side w) (u : S i j side w .first) (label : Bool) :
    writeDiagonalSector adjacent side v .outer (withCircle adjacent side u label) =
      (v.circleOne u ^^ (label && v.circleX u)) := by
  simp [writeDiagonalSector]

private theorem suffix_circle_read (v : Coordinates i j side w) (u : S i j side w .first) (label : Bool) :
    suffixD (writeDiagonalSector adjacent side v .outer) (withCircle adjacent side u label) =
      (suffixD v.circleOne u ^^ (label && suffixD v.circleX u)) := by
  rw [← suffixD_withCircle adjacent (writeDiagonalSector adjacent side v .outer) label]
  cases label
  · have eq : (fun z => writeDiagonalSector adjacent side v .outer (withCircle adjacent side z false)) =
        v.circleOne := funext fun z => by simp [circle_read]
    rw [eq]
    simp
  · have eq : (fun z => writeDiagonalSector adjacent side v .outer (withCircle adjacent side z true)) =
        add v.circleOne v.circleX := funext fun z => by simp [circle_read, add]
    rw [eq, suffixD_add]
    simp [add]

private theorem move_self (s : Sector) (h : circles s = 0) (u : S i j side w s) :
    move adjacent (show OrdinaryMatch side s side s from ⟨rfl,h,h⟩) u = u :=
  ext_exterior adjacent h (move_suffixBits ..) (fun _ hx test => move_exterior adjacent _ _ hx test)

private theorem originLast_eq (v : Vector (S i j side w .none)) (u : S i j side w .first) :
    localD .noneLast v (move adjacent (firstLastMatch side) u) = localD .noneFirst v u := by
  have moveD := localD_move (a := .noneFirst) (b := .noneLast) adjacent rfl rfl
    (show OrdinaryMatch side .none side .none from ⟨rfl,rfl,rfl⟩)
    (firstLastMatch side) v u
  have eq : (v ∘ move adjacent (show OrdinaryMatch side .none side .none from ⟨rfl,rfl,rfl⟩)) = v := by
    funext z
    exact congrArg v (move_self i j adjacent side w .none rfl z)
  rw [eq] at moveD
  exact moveD.symm

private theorem write_differential_at (v : Coordinates i j side w) {s : Sector} (u : S i j side w s) :
    differential (writeDiagonal adjacent side v) u.val =
      (headD (writeDiagonal adjacent side v) s u ^^ suffixD (writeDiagonalSector adjacent side v s) u) := by
  rw [differential_split _ u, restrict_write]

private theorem write_circle_merge (v : Coordinates i j side w) (u : S i j side w .first) :
    localD .outerAll (writeDiagonalSector adjacent side v .outer) (move adjacent (firstAllMatch side) u) =
      (v.circleOne u ^^ localD .outerAll
        (fun z => circleLabel side z && v.circleX (withoutCircle adjacent side z))
        (move adjacent (firstAllMatch side) u)) := by
  let v1 : Vector (S i j side w .outer) := fun z => v.circleOne (withoutCircle adjacent side z)
  let vX : Vector (S i j side w .outer) := fun z => circleLabel side z && v.circleX (withoutCircle adjacent side z)
  have joined : writeDiagonalSector adjacent side v .outer = add v1 vX := rfl
  rw [joined, localD_add]
  change (localD .outerAll v1 (move adjacent (firstAllMatch side) u) ^^
    localD .outerAll vX (move adjacent (firstAllMatch side) u)) = _
  rw [show localD .outerAll v1 (move adjacent (firstAllMatch side) u) = v.circleOne u from
    mergeD_one adjacent side v.circleOne u]

private theorem xor_reverse (a b c : Bool) : ((a ^^ b) ^^ c) = ((c ^^ b) ^^ a) := by decide +revert
private theorem xor_rotate (a b c : Bool) : ((a ^^ b) ^^ c) = ((b ^^ c) ^^ a) := by decide +revert
private theorem xor_partition (a b c d e f : Bool) :
    (((a ^^ b) ^^ c) ^^ ((d ^^ e) ^^ f)) = (((a ^^ d) ^^ (b ^^ e)) ^^ (c ^^ f)) := by decide +revert
private theorem xor_circleX (x first last one : Bool) :
    ((x ^^ first) ^^ last) = ((last ^^ first) ^^ (one ^^ (one ^^ x))) := by decide +revert
private theorem xor_top (s p x one r : Bool) :
    ((((s ^^ p) ^^ x) ^^ one) ^^ r) = ((r ^^ ((one ^^ x) ^^ p)) ^^ s) := by decide +revert

private theorem suffix_circle_read_raw (v : Coordinates i j side w) (u : S i j side w .first) (label : Bool) :
    suffixD (fun z => v.circleOne (withoutCircle adjacent side z) ^^
      (circleLabel side z && v.circleX (withoutCircle adjacent side z))) (withCircle adjacent side u label) =
      (suffixD v.circleOne u ^^ (label && suffixD v.circleX u)) :=
  suffix_circle_read i j adjacent side w v u label

private theorem write_circle_merge_raw (v : Coordinates i j side w) (u : S i j side w .first) :
    localD .outerAll (fun z => v.circleOne (withoutCircle adjacent side z) ^^
      (circleLabel side z && v.circleX (withoutCircle adjacent side z))) (move adjacent (firstAllMatch side) u) =
      (v.circleOne u ^^ localD .outerAll
        (fun z => circleLabel side z && v.circleX (withoutCircle adjacent side z))
        (move adjacent (firstAllMatch side) u)) :=
  write_circle_merge i j adjacent side w v u

/-- The abstract matrix is the concrete differential in the independent-circle
coordinates. The ordinary components still use their idempotent labels. -/
theorem diagonalModel_matrix (v : Coordinates i j side w) :
    (diagonalModel i j adjacent side w).d v =
      readDiagonal adjacent side (differential (writeDiagonal adjacent side v)) := by
  apply Cochains.ext
  · funext u
    simp [Model.d, diagonalModel, diagonalCore, suffixLinear, readDiagonal,
      write_differential_at i j adjacent side w v u, headD, writeDiagonalSector]
  · funext u
    simp only [Model.d, diagonalModel, diagonalCore, suffixLinear, saddleLinear, readDiagonal,
      Function.comp_apply, write_differential_at i j adjacent side w v u, headD, restrict_write,
      writeDiagonalSector, add, Bool.xor_comm]
  · funext u
    simp only [Model.d, diagonalModel, diagonalCore, suffixLinear, saddleLinear, readDiagonal,
      Function.comp_apply, write_differential_at i j adjacent side w v u, headD, restrict_write,
      writeDiagonalSector, add, Bool.xor_comm]
  · funext u
    simp only [Model.d, diagonalModel, diagonalCore, suffixLinear, saddleLinear, readDiagonal,
      write_differential_at, headD, restrict_write, writeDiagonalSector, add, originLast_eq]
    rw [← suffixD_move adjacent (firstLastMatch side)]
    have f : ((fun z => v.last (move adjacent (firstLastMatch side).reverse z)) ∘
        move adjacent (firstLastMatch side)) = v.last := funext fun z => by simp
    rw [f, Bool.xor_comm]
  · funext u
    simp only [Model.d, diagonalModel, diagonalCore, suffixLinear, saddleLinear, readDiagonal,
      Function.comp_apply, write_differential_at i j adjacent side w v u, headD, restrict_write,
      writeDiagonalSector, add]
    exact xor_reverse (suffixD v.firstMiddle u) (localD .firstFirstMiddle v.first u) (localD .middleFirstMiddle v.middle u)
  · funext u
    simp only [Model.d, diagonalModel, diagonalCore, suffixLinear, readDiagonal, add,
      write_differential_at, headD, restrict_write, writeDiagonalSector]
    rw [xor_partition, suffix_circle_read_raw i j adjacent side w v u false,
      suffix_circle_read_raw i j adjacent side w v u true, show
      (localD .lastOuter (fun z => v.last (move adjacent (firstLastMatch side).reverse z))
        (withCircle adjacent side u false) ^^
      localD .lastOuter (fun z => v.last (move adjacent (firstLastMatch side).reverse z))
        (withCircle adjacent side u true)) = v.last u from
      (last_splitD_X adjacent side _ u).trans (congrArg v.last (move_reverse adjacent (firstLastMatch side) u)),
      first_splitD_X adjacent side]
    simp only [Bool.false_and, Bool.true_and, Bool.xor_false]
    exact xor_circleX (suffixD v.circleX u) (v.first u) (v.last u) (suffixD v.circleOne u)
  · funext u
    simp only [Model.d, diagonalModel, diagonalCore, suffixLinear, saddleLinear, compose, pull,
      lastSaddle, readDiagonal, add, write_differential_at, headD, restrict_write,
      writeDiagonalSector, Function.comp_apply]
    rw [suffix_circle_read_raw i j adjacent side w v u false, Bool.false_and, Bool.xor_false]
    exact xor_reverse (suffixD v.circleOne u) (localD .firstOuter v.first (withCircle adjacent side u false))
      (localD .lastOuter (v.last ∘ move adjacent (firstLastMatch side).reverse) (withCircle adjacent side u false))
  · funext u
    simp only [Model.d, diagonalModel, diagonalCore, suffixLinear, saddleLinear, compose, pull,
      lastSaddle, readDiagonal, add, write_differential_at, headD, restrict_write,
      writeDiagonalSector, Function.comp_apply]
    exact xor_rotate (suffixD v.middleLast u)
      (localD .lastMiddleLast (v.last ∘ move adjacent (firstLastMatch side).reverse) u)
      (localD .middleMiddleLast v.middle u)
  · funext u
    simp only [Model.d, diagonalModel, diagonalCore, suffixLinear, saddleLinear, compose, pull, mask,
      readDiagonal, add, write_differential_at, headD, restrict_write,
      writeDiagonalSector, Function.comp_apply]
    rw [← suffixD_move adjacent (firstAllMatch side)]
    have f : ((fun z => v.top (move adjacent (firstAllMatch side).reverse z)) ∘
        move adjacent (firstAllMatch side)) = v.top := funext fun z => by simp
    rw [f, write_circle_merge_raw i j adjacent side w v u]
    exact xor_top (suffixD v.top u) (localD .firstMiddleAll v.firstMiddle (move adjacent (firstAllMatch side) u))
      (localD .outerAll (fun z => circleLabel side z && v.circleX (withoutCircle adjacent side z))
        (move adjacent (firstAllMatch side) u))
      (v.circleOne u) (localD .middleLastAll v.middleLast (move adjacent (firstAllMatch side) u))

/-- The concrete matrix squares to zero in the independent-circle coordinates. -/
theorem diagonalModel_square (v : Coordinates i j side w) :
    (diagonalModel i j adjacent side w).d ((diagonalModel i j adjacent side w).d v) =
      Cochains.zero := by
  rw [diagonalModel_matrix, diagonalModel_matrix, write_readDiagonal,
    Jones.Khovanov.BarNatan.differential_square, readDiagonal_zero]

section Transport

variable {left right next : Side} {s t u : Sector} {a b : Arrow}

/-- Reindex cochains by the ordinary state transport. -/
noncomputable def moveCoefficients (m : OrdinaryMatch left s right t) :
    LinearEquiv (S i j left w s) (S i j right w t) where
  forward := pull (move adjacent m.reverse)
  backward := pull (move adjacent m)
  forward_backward v := by funext z; exact congrArg v (move_reverse adjacent m.reverse z)
  backward_forward v := by funext z; exact congrArg v (move_reverse adjacent m z)

theorem moveCoefficients_forward (m : OrdinaryMatch left s right t)
    (v : Vector (S i j left w s)) :
    (moveCoefficients i j adjacent w m).forward.map v = v ∘ move adjacent m.reverse := rfl

theorem moveCoefficients_backward (m : OrdinaryMatch left s right t)
    (v : Vector (S i j right w t)) :
    (moveCoefficients i j adjacent w m).backward.map v = v ∘ move adjacent m := rfl

private theorem match_comp (m : OrdinaryMatch left s right t) (k : OrdinaryMatch right t next u) :
    OrdinaryMatch left s next u :=
  ⟨m.same.trans k.same, m.source, k.target⟩

private theorem move_comp (m : OrdinaryMatch left s right t) (k : OrdinaryMatch right t next u)
    (z : S i j left w s) :
    move adjacent k (move adjacent m z) = move adjacent (match_comp m k) z := by
  apply ext_exterior adjacent k.target
  · simp
  · intro x hx row
    exact (move_exterior adjacent k _ hx row).trans
      ((move_exterior adjacent m z hx row).trans (move_exterior adjacent (match_comp m k) z hx row).symm)

private theorem suffix_transported (m : OrdinaryMatch left s right t) :
    (suffixLinear s).transport (moveCoefficients i j adjacent w m) (moveCoefficients i j adjacent w m) =
      suffixLinear t := by
  apply Linear.ext
  funext v z
  exact (suffixD_move adjacent m v (move adjacent m.reverse z)).trans
    (congrArg (suffixD v) (move_reverse adjacent m.reverse z))

private theorem saddle_transported (ha : a.tie left = none) (hb : b.tie right = none)
    (m : OrdinaryMatch left a.source right b.source) (k : OrdinaryMatch left a.target right b.target) :
    (saddleLinear a).transport (moveCoefficients i j adjacent w m) (moveCoefficients i j adjacent w k) =
      saddleLinear b := by
  apply Linear.ext
  funext v z
  exact (localD_move adjacent ha hb m k v (move adjacent k.reverse z)).trans
    (congrArg (localD b v) (move_reverse adjacent k.reverse z))

private theorem last_saddle_transported {a : Arrow} (src : a.source = .last)
    (ha : a.tie left = none) (hb : b.tie right = none)
    (m : OrdinaryMatch left .first right b.source) (k : OrdinaryMatch left a.target right b.target) :
    (lastSaddle i j adjacent left w a src).transport (moveCoefficients i j adjacent w m)
      (moveCoefficients i j adjacent w k) = saddleLinear b := by
  cases a <;> try contradiction
  all_goals
    apply Linear.ext
    funext v z
    let joined := match_comp (firstLastMatch left).reverse m
    have eq (x : S i j left w .last) :
        v (move adjacent m (move adjacent (firstLastMatch left).reverse x)) = v (move adjacent joined x) :=
      congrArg v (move_comp i j adjacent w (firstLastMatch left).reverse m x)
    have h := localD_move adjacent ha hb joined k v (move adjacent k.reverse z)
    refine (congrArg (fun f => localD _ f (move adjacent k.reverse z)) (funext eq)).trans
      (h.trans (congrArg (localD b v) (move_reverse adjacent k.reverse z)))

private theorem saddle_transported_to_last {b : Arrow} (src : b.source = .last)
    (ha : a.tie left = none) (hb : b.tie right = none)
    (m : OrdinaryMatch left a.source right .first) (k : OrdinaryMatch left a.target right b.target) :
    (saddleLinear a).transport (moveCoefficients i j adjacent w m) (moveCoefficients i j adjacent w k) =
      lastSaddle i j adjacent right w b src := by
  cases b <;> try contradiction
  all_goals
    apply Linear.ext
    funext v z
    let joined := match_comp m (firstLastMatch right)
    let f : Vector (S i j right w .last) := v ∘ move adjacent (firstLastMatch right).reverse
    have eq (x : S i j left w a.source) : v (move adjacent m x) = f (move adjacent joined x) := by
      rw [← move_comp i j adjacent w m (firstLastMatch right)]
      exact congrArg v (move_reverse adjacent (firstLastMatch right) (move adjacent m x)).symm
    have h := localD_move adjacent ha hb joined k f (move adjacent k.reverse z)
    refine (congrArg (fun q => localD a q (move adjacent k.reverse z)) (funext eq)).trans
      (h.trans (congrArg (localD _ f) (move_reverse adjacent k.reverse z)))

/-- The state charts put the right retained sectors in the left ordering,
with the two single smoothings and their composites exchanged. -/
noncomputable def swapChart : Chart
    (S i j .bab w .none) (S i j .bab w .first) (S i j .bab w .middle)
      (S i j .bab w .firstMiddle) (S i j .bab w .middleLast)
    (S i j .aba w .none) (S i j .aba w .middle) (S i j .aba w .first)
      (S i j .aba w .middleLast) (S i j .aba w .firstMiddle) where
  origin := moveCoefficients i j adjacent w ⟨rfl,rfl,rfl⟩
  first := moveCoefficients i j adjacent w ⟨rfl,rfl,rfl⟩
  middle := moveCoefficients i j adjacent w ⟨rfl,rfl,rfl⟩
  firstMiddle := moveCoefficients i j adjacent w ⟨rfl,rfl,rfl⟩
  middleLast := moveCoefficients i j adjacent w ⟨rfl,rfl,rfl⟩

/-- After exchanging the two single smoothings and their ordered composites,
the concrete retained matrices are the same. -/
theorem diagonalCore_swap :
    (diagonalCore i j adjacent .bab w).transport (swapChart i j adjacent w) =
      (diagonalCore i j adjacent .aba w).flip := by
  apply Core.ext <;> simp only [diagonalCore, Core.transport, swapChart, Core.flip]
  · exact suffix_transported i j adjacent w (left := .bab) (right := .aba) (s := .none) (t := .none)
      ⟨rfl,rfl,rfl⟩
  · exact suffix_transported i j adjacent w (left := .bab) (right := .aba) (s := .first) (t := .middle)
      ⟨rfl,rfl,rfl⟩
  · exact suffix_transported i j adjacent w (left := .bab) (right := .aba) (s := .middle) (t := .first)
      ⟨rfl,rfl,rfl⟩
  · exact suffix_transported i j adjacent w (left := .bab) (right := .aba) (s := .firstMiddle) (t := .middleLast)
      ⟨rfl,rfl,rfl⟩
  · exact suffix_transported i j adjacent w (left := .bab) (right := .aba) (s := .middleLast) (t := .firstMiddle)
      ⟨rfl,rfl,rfl⟩
  · exact saddle_transported i j adjacent w (left := .bab) (right := .aba)
      (a := .noneFirst) (b := .noneMiddle) rfl rfl
      ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  · exact saddle_transported i j adjacent w (left := .bab) (right := .aba)
      (a := .noneMiddle) (b := .noneFirst) rfl rfl
      ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  · exact saddle_transported i j adjacent w (left := .bab) (right := .aba)
      (a := .firstFirstMiddle) (b := .middleMiddleLast) rfl rfl
      ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  · exact saddle_transported_to_last i j adjacent w (left := .bab) (right := .aba)
      (a := .middleFirstMiddle) (b := .lastMiddleLast) rfl rfl rfl
      ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  · exact last_saddle_transported i j adjacent w (left := .bab) (right := .aba)
      (a := .lastMiddleLast) (b := .middleFirstMiddle) rfl rfl rfl
      ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  · exact saddle_transported i j adjacent w (left := .bab) (right := .aba)
      (a := .middleMiddleLast) (b := .firstFirstMiddle) rfl rfl
      ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

end Transport

end Jones.Khovanov.BarNatanReidemeisterThree
