import Proofs.CoxeterClosureComponents
import Proofs.FourStrandIntegerTrace
import Proofs.FourStrandOverlapReplayData
import Proofs.OverlapMarkovMoves
import Proofs.OverlapPartition

/-! Shorten an overlap using a repeated seven-crossing, four-strand lower factor. -/

namespace Jones.FourStrandOverlapShortening

open CoxeterBraid OverlapPartition SignedArtin SingletonCut

private abbrev Word := BraidWord 3

private structure Reached (source : Word) where
  word : Word
  sound {right : Nat} (high : BraidWord right) :
    MarkovEquivalent (overlap source high) (overlap word high)

private def Reached.extend (path : Reached source) (step : Reached path.word) : Reached source :=
  ⟨step.word, fun high => (path.sound high).trans (step.sound high)⟩

private def localEdits : (w : Word) → List {v : Word // Equivalent w v}
  | a :: b :: tail =>
    let cancel := if opposite : b = ⟨a.index,a.sign.flip⟩ then
      [⟨tail, by
        subst b
        exact .step (.context [] tail (.cancel a.index a.sign))⟩]
      else []
    let commute := if apart : a.index.val+1 < b.index.val ∨ b.index.val+1 < a.index.val then
      [⟨b :: a :: tail, (commute_signed a.index b.index a.sign b.sign apart).context [] tail⟩]
      else []
    let braid := match tail with
      | c :: rest =>
        if same : c.index = a.index then
          if adjacent : a.index.val+1 = b.index.val ∨ b.index.val+1 = a.index.val then
            ((braidReplacement a.index b.index a.sign b.sign c.sign adjacent).map
              fun ⟨v, move⟩ => ⟨v ++ rest, by
                have third : (⟨a.index,c.sign⟩ : Crossing 3) = c := by cases c; simp_all
                simpa only [List.nil_append,List.cons_append,third] using move.context [] rest⟩).toList
          else []
        else []
      | [] => []
    cancel ++ commute ++ braid
  | _ => []

private def atCut (w : Word) (cut : Nat) : List (Reached w) :=
  (localEdits (w.drop cut)).map fun ⟨tail, edit⟩ =>
    ⟨w.take cut ++ tail, fun high =>
      overlap_artin_low (by simpa using edit.context (w.take cut) []) high⟩

private def cycleFront : (w : Word) → List (Reached w)
  | [] => []
  | a :: tail =>
    if away : a.index.val+1 < 3 then
      [⟨tail ++ [a], fun high => overlap_cycle_low [a] tail high (by simpa using away)⟩]
    else []

private def cycleBack (w : Word) : List (Reached w) :=
  match last : w.getLast? with
  | none => []
  | some a =>
    if away : a.index.val+1 < 3 then
      let head := w.dropLast
      have shape : w = head ++ [a] := by
        obtain ⟨body,equal⟩ := List.getLast?_eq_some_iff.mp last
        simp [head,equal]
      [⟨a :: head, fun high => shape ▸ (overlap_cycle_low [a] head high (by simpa using away)).symm⟩]
    else []

private def neighbors (w : Word) : List (Reached w) :=
  cycleFront w ++ cycleBack w ++ (List.range w.length).flatMap (atCut w)

private def shorter (w : Word) : Prop :=
  w.length < 7 ∨ (w.length = 7 ∧ ∃ i : Fin 3, (w.map Crossing.index).count i = 1)

private def shorterTest (w : Word) : Bool :=
  decide (w.length < 7) || (w.length == 7 && (List.finRange 3).any (fun i => (w.map Crossing.index).count i == 1))

private theorem shorter_of_test (w : Word) (test : shorterTest w = true) : shorter w := by
  simpa [shorterTest,shorter] using test

-- Positive decimal digits select successive neighbors, starting with the units digit.
private def replay (source : Word) (fuel : Nat) (code : Nat) (current : Reached source) :
    Option {path : Reached source // shorter path.word} := do
  if code = 0 then
    if passed : shorterTest current.word = true then some ⟨current, shorter_of_test _ passed⟩ else none
  else
    match fuel with
    | 0 => none
    | fuel+1 =>
      let digit := code % 10
      if digit = 0 then none else
      let move ← (neighbors current.word)[digit-1]?
      replay source fuel (code / 10) (current.extend move)

private def certificate (w : Word) (code : Nat) :=
  replay w 8 code ⟨w,fun high => .refl (overlap w high)⟩

private def eligible (order : List (Fin 3)) : Bool :=
  (List.finRange 3).all (fun i => 2 ≤ order.count i) && ClosurePermutation.cycleCount order == 1

private def orders : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => (List.finRange 3).flatMap fun i => (orders n).map (i :: ·)

private theorem mem_orders (order : List (Fin 3)) : order ∈ orders order.length := by
  induction order with
  | nil => exact List.mem_cons_self
  | cons i tail ih =>
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map_of_mem ih⟩

private def signed : List (Fin 3) → List Word
  | [] => [[]]
  | i :: tail => (signed tail).flatMap fun w => [⟨i,.positive⟩ :: w, ⟨i,.negative⟩ :: w]

private theorem mem_signed (w : Word) : w ∈ signed (w.map Crossing.index) := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons a w ih =>
    obtain ⟨i,s⟩ := a
    exact List.mem_flatMap.mpr ⟨w,ih,by cases s <;> simp⟩

private def checkWord (w : Word) (code : Nat) : Bool :=
  if code = 0 then !TL₄.unitAtTwo w else (certificate w code).isSome

private def checkSigned : List Word → List Nat → Bool
  | [], [] => true
  | w :: ws, code :: codes => checkWord w code && checkSigned ws codes
  | _, _ => false

private theorem certificate_of_checkSigned (ws : List Word) (codes : List Nat)
    (checked : checkSigned ws codes = true) (w : Word) (mem : w ∈ ws) (passes : TL₄.unitAtTwo w = true) :
    ∃ code, (certificate w code).isSome = true := by
  induction ws generalizing codes with
  | nil => simp at mem
  | cons v ws ih =>
    cases codes with
    | nil => simp [checkSigned] at checked
    | cons code codes =>
      simp only [checkSigned,Bool.and_eq_true] at checked
      obtain ⟨first,tail⟩ := checked
      rcases List.mem_cons.mp mem with rfl | inTail
      · by_cases zero : code = 0
        · simp [checkWord,passes,zero] at first
        · exact ⟨code,by simpa [checkWord,zero] using first⟩
      · exact ih codes tail inTail

private def checkOrder (table : List (List (Fin 3) × List Nat)) (order : List (Fin 3)) : Bool :=
  !eligible order || checkSigned (signed order) ((table.lookup order).getD [])

private def checkPrefix (table : List (List (Fin 3) × List Nat)) (head : List (Fin 3)) : Bool :=
  (orders (7-head.length)).all fun tail => checkOrder table (head ++ tail)

private theorem split_at_seam (w : Word) (member : (2 : Fin 3) ∈ w.map Crossing.index) :
    ∃ (front : Word) (c : Crossing 3) (back : Word), w = front ++ c :: back ∧ c.index = 2 ∧
      ∀ a ∈ front, a.index.val+1 < 3 := by
  induction w with
  | nil => simp at member
  | cons a tail ih =>
    by_cases seam : a.index = 2
    · exact ⟨[],a,tail,rfl,seam,by simp⟩
    have tailMember : (2 : Fin 3) ∈ tail.map Crossing.index := by
      simpa [Ne.symm seam] using member
    obtain ⟨front,c,back,rfl,index,away⟩ := ih tailMember
    refine ⟨a :: front,c,back,rfl,index,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with equal | inFront
    · subst d
      have h := a.index.isLt
      have ne : a.index.val ≠ 2 := by
        intro same
        exact seam (Fin.ext same)
      omega
    · exact away d inFront

private theorem shortened_of_check (table : List (List (Fin 3) × List Nat)) (checked : checkPrefix table [2] = true)
    (low : Word) (high : BraidWord right) (seven : low.length = 7)
    (knot : IsKnot ⟨3,low⟩) (unit : jonesCoefficient ⟨3,low⟩ = oneCoefficient)
    (repeated : ∀ i, 2 ≤ (low.map Crossing.index).count i) :
    ∃ b : Braid, MarkovEquivalent (overlap low high) b ∧ b.word.length < (overlap low high).word.length := by
  have seam : (2 : Fin 3) ∈ low.map Crossing.index := List.count_pos_iff.mp (by have := repeated 2; omega)
  obtain ⟨front,c,back,rfl,index,away⟩ := split_at_seam low seam
  let w := c :: (back ++ front)
  have letters : w.length = 7 := by simp [w] at *; omega
  have rotate : MarkovEquivalent ⟨3,front ++ c :: back⟩ ⟨3,w⟩ :=
    .step (.cycle front (c :: back))
  have cycle := overlap_cycle_low front (c :: back) high away
  have wKnot := isKnot_of_markov rotate knot
  have wUnit := (jonesCoefficient_markov rotate).symm.trans unit
  have counts (i : Fin 3) : 2 ≤ (w.map Crossing.index).count i := by
    have h := repeated i
    change 2 ≤ (((c :: back) ++ front).map Crossing.index).count i
    simpa only [List.map_append,List.count_append,Nat.add_comm] using h
  have candidate : eligible (w.map Crossing.index) = true := by
    simp only [eligible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨fun i _ => counts i, (closureCount_eq_cycleCount _).symm.trans
      ((isKnot_iff_closureCount _).mp wKnot)⟩
  let tail := (back ++ front).map Crossing.index
  have size : tail.length = 6 := by simpa [w,tail] using letters
  have listed : tail ∈ orders 6 := size ▸ mem_orders tail
  have covered := List.all_eq_true.mp checked tail listed
  change checkOrder table ([2] ++ tail) = true at covered
  have shape : w.map Crossing.index = [2] ++ tail := by simp [w,tail,index]
  rw [← shape] at covered
  have pass : checkSigned (signed (w.map Crossing.index))
      ((table.lookup (w.map Crossing.index)).getD []) = true := by
    simpa [checkOrder,candidate] using covered
  obtain ⟨code,success⟩ := certificate_of_checkSigned _ _ pass w (mem_signed w) (TL₄.unitAtTwo_of_unit _ wUnit)
  cases cert : certificate w code with
  | none => simp [cert] at success
  | some path =>
    have move := cycle.trans (path.val.sound high)
    have oldSize : (overlap (front ++ c :: back) high).word.length = 7 + high.length := by
      simp only [overlap,List.length_append,List.length_map,seven]
    have newSize : (overlap path.val.word high).word.length = path.val.word.length + high.length := by
      simp [overlap]
    rcases path.property with short | ⟨seven',i,once⟩
    · exact ⟨overlap path.val.word high,move,by omega⟩
    · let j : Fin (3+right) := ⟨i.val,by have := i.isLt; omega⟩
      have once' : ((overlap path.val.word high).word.map Crossing.index).count j = 1 :=
        (overlap_count_lower path.val.word high i).trans once
      obtain ⟨small,_,less,trim⟩ := collapse_singleton_at (overlap path.val.word high) j once'
      exact ⟨small,move.trans trim,by omega⟩

section ReplayChecks

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem checked00 : checkPrefix replayTable [2,0,0] = true := by decide +kernel
private theorem checked01 : checkPrefix replayTable [2,0,1] = true := by decide +kernel
private theorem checked02 : checkPrefix replayTable [2,0,2] = true := by decide +kernel
private theorem checked10 : checkPrefix replayTable [2,1,0] = true := by decide +kernel
private theorem checked11 : checkPrefix replayTable [2,1,1] = true := by decide +kernel
private theorem checked12 : checkPrefix replayTable [2,1,2] = true := by decide +kernel
private theorem checked20 : checkPrefix replayTable [2,2,0] = true := by decide +kernel
private theorem checked21 : checkPrefix replayTable [2,2,1] = true := by decide +kernel
private theorem checked22 : checkPrefix replayTable [2,2,2] = true := by decide +kernel

end ReplayChecks

private theorem checked_batch (i j : Fin 3) : checkPrefix replayTable [2,i,j] = true := by
  rcases TL₄.fin_three i with rfl | rfl | rfl <;> rcases TL₄.fin_three j with rfl | rfl | rfl
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked20
  · exact checked21
  · exact checked22

private theorem checked_replays : checkPrefix replayTable [2] = true := by
  change (((List.finRange 3).flatMap fun i =>
    ((List.finRange 3).flatMap fun j => (orders 4).map (j :: ·)).map (i :: ·)).all fun w =>
      checkOrder replayTable (2 :: w)) = true
  simp only [List.all_flatMap,List.all_map,Function.comp_def]
  exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => checked_batch i j

/-- A seven-crossing unit-Jones knot factor with repeated generators can
shorten its overlap with any upper braid word. -/
theorem shorten_overlap (low : BraidWord 3) (high : BraidWord right) (seven : low.length = 7)
    (knot : IsKnot ⟨3,low⟩) (unit : jonesCoefficient ⟨3,low⟩ = oneCoefficient)
    (repeated : ∀ i, 2 ≤ (low.map Crossing.index).count i) :
    ∃ b : Braid, MarkovEquivalent (overlap low high) b ∧ b.word.length < (overlap low high).word.length :=
  shortened_of_check replayTable checked_replays low high seven knot unit repeated

end Jones.FourStrandOverlapShortening
