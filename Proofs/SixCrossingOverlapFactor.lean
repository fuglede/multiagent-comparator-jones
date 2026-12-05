import Proofs.DoubledSmallFactor
import Proofs.ThreeStrandBurauSpecialization
import Proofs.OverlapPartition

/-! Lift short reductions of three-strand factors to overlapping braids. -/
namespace Jones.SingletonCut

open SignedArtin BurauNormalForm
open OverlapPartition (overlap_unit_knot_factors)

private abbrev Word := BraidWord 2

-- Only cycles of crossings away from the seam lift to the larger braid.
private structure Reached (source : Word) where
  word : Word
  move {right : Nat} (high : BraidWord right) :
    MarkovEquivalent (overlap source high) (overlap word high)

private def Reached.extend (path : Reached source) (step : Reached path.word) : Reached source :=
  ⟨step.word, fun high => (path.move high).trans (step.move high)⟩

private def Reached.artin {v : Word} (move : Equivalent source v) : Reached source :=
  ⟨v, fun high => overlap_artin_low move high⟩

private def braidAt (w : Word) (offset : Nat) : Option (Reached w) := do
  match parts : w.drop offset with
  | a :: b :: c :: rest =>
    if equal : c.index = a.index then
      if adjacent : a.index.val + 1 = b.index.val ∨ b.index.val + 1 = a.index.val then do
        let replacement ← braidReplacement a.index b.index a.sign b.sign c.sign adjacent
        have same : (⟨a.index,c.sign⟩ : Crossing 2) = c := by cases c; simp_all
        have ctx : Equivalent w (w.take offset ++ replacement.val ++ rest) := by
          have form := List.take_append_drop offset w
          rw [parts] at form
          apply (congrArg (fun source => Equivalent source (w.take offset ++ replacement.val ++ rest)) form).mp
          cases a
          cases b
          simpa only [same,List.append_assoc,List.cons_append,List.nil_append] using
            replacement.property.context (w.take offset) rest
        return .artin ctx
      else none
    else none
  | _ => none

private def cancelAt (w : Word) (offset : Nat) : Option (Reached w) :=
  match parts : w.drop offset with
  | a :: b :: rest =>
    if opposite : b = ⟨a.index,a.sign.flip⟩ then
      have form := List.take_append_drop offset w
      have move := (Equivalent.step (.cancel a.index a.sign)).context (w.take offset) rest
      have ctx : Equivalent w (w.take offset ++ rest) := by
        rw [parts,opposite] at form
        apply (congrArg (fun source => Equivalent source (w.take offset ++ rest)) form).mp
        cases a
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using move
      some (.artin ctx)
    else none
  | _ => none

private def insertAt (w : Word) (offset : Nat) (a : Crossing 2) : Reached w :=
  let after := w.drop offset
  let before := w.take offset
  let target := before ++ a :: ⟨a.index,a.sign.flip⟩ :: after
  have move : Equivalent target w := by
    obtain ⟨i,s⟩ := a
    simpa only [target,before,after,List.append_assoc,List.cons_append,List.nil_append,List.take_append_drop] using
      (Equivalent.step (.cancel i s)).context (w.take offset) after
  Reached.artin move.symm

private def cycleFront : (w : Word) → List (Reached w)
  | [] => []
  | a :: tail =>
    if away : a.index = 0 then
      [⟨tail ++ [a], fun high =>
        overlap_cycle_low [a] tail high (by simp [away])⟩]
    else []

private def cycleBack (w : Word) : List (Reached w) :=
  match equation : w.getLast? with
  | none => []
  | some a =>
    if away : a.index = 0 then
      let head := w.dropLast
      have shape : w = head ++ [a] := by
        obtain ⟨body,equal⟩ := List.getLast?_eq_some_iff.mp equation
        simp [head,equal]
      [⟨a :: head, fun high =>
          shape ▸ (overlap_cycle_low [a] head high (by simp [away])).symm⟩]
    else []

private def letters : List (Crossing 2) :=
  [⟨0,.positive⟩,⟨0,.negative⟩,⟨1,.positive⟩,⟨1,.negative⟩]

private def neighbors (allowInsert : Bool) (w : Word) : List (Reached w) :=
  let positions := List.range w.length
  positions.filterMap (braidAt w) ++ positions.filterMap (cancelAt w) ++ cycleFront w ++ cycleBack w ++
    if allowInsert && w.length ≤ 6 then
      (List.range (w.length+1)).flatMap fun i => letters.map (insertAt w i)
    else []

private def singletonIndex (w : Word) : Option {i : Fin 2 // (w.map Crossing.index).count i = 1} :=
  if h : (w.map Crossing.index).count 0 = 1 then some ⟨0,h⟩
  else if h : (w.map Crossing.index).count 1 = 1 then some ⟨1,h⟩
  else none

private def search (allowInsert : Bool) (source : Word) :
    Nat → List (Reached source) → List Word →
      Option {path : Reached source // ∃ i : Fin 2, (path.word.map Crossing.index).count i = 1}
  | 0, _, _ => none
  | _, [], _ => none
  | gas+1, current :: pending, seen =>
    match singletonIndex current.word with
    | some ⟨i,once⟩ => some ⟨current,i,once⟩
    | none =>
      let fresh := ((neighbors allowInsert current.word).map current.extend).filter fun r =>
        !(seen.contains r.word)
      search allowInsert source gas (pending ++ fresh) (fresh.map Reached.word ++ seen)

private def certificate (w : Word) :=
  let start : Reached w := ⟨w,fun high => .refl (overlap w high)⟩
  (search false w 128 [start] [w]).orElse fun _ => search true w 768 [start] [w]

private def atAngles (w : Word) : Bool :=
  burauClosureSquareAtMinusOne (ArtinWord.ofWord w) == 1 &&
    burauClosureAtFour (ArtinWord.ofWord w) == 1

private def checked (w : Word) : Bool := !(atAngles w) || (certificate w).isSome

private def words : Nat → List Word
  | 0 => [[]]
  | n+1 => letters.flatMap fun a => (words n).map (a :: ·)

private theorem mem_words (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons a tail ih =>
    have eligible : a ∈ letters := by
      obtain ⟨i,s⟩ := a
      have index : i = 0 ∨ i = 1 := by
        have limit := i.isLt
        simp only [← Fin.val_inj]
        omega
      rcases index with rfl | rfl <;> cases s <;> decide
    exact List.mem_flatMap.mpr ⟨a,eligible,List.mem_map_of_mem ih⟩

private def checkedAfter (a b : Crossing 2) : Bool :=
  ((words 4).map fun w => a :: b :: w).all checked

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem checked_batches (a b : Crossing 2) (ha : a ∈ letters) (hb : b ∈ letters) :
    checkedAfter a b = true := by
  simp only [letters,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem checked_six : (words 6).all checked = true := by
  change ((letters.flatMap fun a => ((letters.flatMap fun b => (words 4).map (b :: ·)).map
    (a :: ·))).all checked) = true
  simp only [List.all_flatMap,List.all_map,Function.comp_def]
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  simpa only [checkedAfter,List.all_map,Function.comp_def] using checked_batches a b ha hb

/-- A six-crossing, three-strand lower factor of a unit-Jones knot can be removed
while leaving the other factor in place. -/
theorem overlap_remove_six_low (low : BraidWord 2) (high : BraidWord right)
    (length : low.length = 6) (knot : IsKnot (overlap low high))
    (unit : jonesCoefficient (overlap low high) = oneCoefficient) :
    MarkovEquivalent (overlap low high) ⟨right,high⟩ := by
  obtain ⟨_,_,lowUnit,_⟩ := overlap_unit_knot_factors low high knot unit
  obtain ⟨minusOne,four⟩ := TL₃.specializedBurau_of_unit low lowUnit
  have angles : atAngles low = true := by simp [atAngles,minusOne,four]
  have listed : low ∈ words 6 := length ▸ mem_words low
  have passed := List.all_eq_true.mp checked_six low listed
  have success : (certificate low).isSome = true := by simpa [checked,angles] using passed
  cases found : certificate low with
  | none => simp [found] at success
  | some reached =>
    obtain ⟨index,once⟩ := reached.property
    obtain ⟨small,trim⟩ := OverlapPartition.overlap_trim_singleton_low reached.val.word high index once
    have move := (reached.val.move high).trans trim
    obtain ⟨_,_,smallUnit,_⟩ := overlap_unit_knot_factors small high (isKnot_of_markov move knot)
      ((jonesCoefficient_markov move).symm.trans unit)
    exact move.trans (overlap_remove_small_low small high (by decide) smallUnit)

end Jones.SingletonCut
