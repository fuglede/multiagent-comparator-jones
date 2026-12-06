import Proofs.BraidDualBand
import Proofs.BraidReductionReplay

/-! A compact certificate for transferring the bottom row of a
rectangular braid diagram to the top. The certificate checks the
two endpoint stairs and the support of the intervening braid word. -/

namespace Jones.BraidRowRotation

open SignedArtin SignedBraidStairs

local infix:50 " ≈ₐ " => Equivalent

private def low (k : Nat) (fits : k ≤ n) : BraidWord n :=
  stair 0 k (by omega) .positive

private def high (k : Nat) (fits : k ≤ n) : BraidWord n :=
  stair k (n-k) (by omega) .positive

private theorem split_stair (k : Nat) (fits : k ≤ n) :
    low n (Nat.le_refl n) = high k fits ++ low k fits := by
  have size : k+(n-k) = n := by omega
  have split := stair_split (n := n) 0 k (n-k) (by omega) .positive
  simpa only [size,Nat.zero_add,low,high] using split

private theorem shift_with_inverse (word : BraidWord n)
    (above : ∀ c ∈ word, 0 < c.index.val) :
    Equivalent (word ++ inverse (low n (Nat.le_refl n)))
      (inverse (low n (Nat.le_refl n)) ++ word.map lowerGap) := by
  let d : BraidWord n := low n (Nat.le_refl n)
  have shift : Equivalent (d ++ word) (word.map lowerGap ++ d) :=
    shift_supported_word 0 n (by omega) .positive word
      (fun c hc => ⟨above c hc, by simp⟩)
  change Equivalent (word ++ inverse d) (inverse d ++ word.map lowerGap)
  calc
    _ ≈ₐ inverse d ++ (d ++ word) ++ inverse d := by
      simpa only [List.append_assoc,List.nil_append] using
        (inverse_append_cancel d).symm.context [] (word ++ inverse d)
    _ ≈ₐ inverse d ++ (word.map lowerGap ++ d) ++ inverse d :=
      shift.context (inverse d) (inverse d)
    _ ≈ₐ _ := by
      simpa only [List.append_assoc,List.append_nil] using
        (append_inverse_cancel d).context (inverse d ++ word.map lowerGap) []

private theorem rotateInterval (enter exit : Nat) (eFits : enter ≤ n) (xFits : exit ≤ n)
    (word : BraidWord n) (above : ∀ c ∈ word, 0 < c.index.val) :
    Equivalent (low enter eFits ++ word ++ inverse (low exit xFits))
      (inverse (high enter eFits) ++ word.map lowerGap ++ high exit xFits) := by
  let q : BraidWord n := inverse (low n (Nat.le_refl n))
  have enterMove : Equivalent (low enter eFits ++ q) (inverse (high enter eFits)) := by
    rw [show q = inverse (low enter eFits) ++ inverse (high enter eFits) by
      change inverse (low n (Nat.le_refl n)) = _
      rw [split_stair enter eFits,BraidDualBand.inverse_append]]
    simpa only [List.append_assoc,List.nil_append] using
      (append_inverse_cancel (low enter eFits)).context [] (inverse (high enter eFits))
  have exitMove : Equivalent (q ++ high exit xFits) (inverse (low exit xFits)) := by
    rw [show q = inverse (low exit xFits) ++ inverse (high exit xFits) by
      change inverse (low n (Nat.le_refl n)) = _
      rw [split_stair exit xFits,BraidDualBand.inverse_append]]
    simpa only [List.append_assoc,List.append_nil] using
      (inverse_append_cancel (high exit xFits)).context (inverse (low exit xFits)) []
  calc
    _ ≈ₐ low enter eFits ++ (word ++ q) ++ high exit xFits := by
      simpa only [List.append_assoc,List.append_nil] using (exitMove.symm.context (low enter eFits ++ word) [])
    _ ≈ₐ low enter eFits ++ (q ++ word.map lowerGap) ++ high exit xFits :=
      (shift_with_inverse word above).context (low enter eFits) (high exit xFits)
    _ ≈ₐ _ := by
      simpa only [List.append_assoc,List.nil_append] using
        enterMove.context [] (word.map lowerGap ++ high exit xFits)

/-- Cuts are measured in crossings. The interval between the two
endpoint stairs has length given by the middle field. -/
structure Edit where
  cut : Nat
  enter : Nat
  middle : Nat
  exit : Nat
  restore : Nat

private def cycle (word : BraidWord n) (cut : Nat) : BraidReduction.Reached word :=
  ⟨word.drop cut ++ word.take cut, by
    have moved := MarkovEquivalent.step (.cycle (word.take cut) (word.drop cut))
    rw [List.take_append_drop] at moved
    exact moved⟩

private def moveAtBeginning (word : BraidWord n) (e : Edit) :
    Option (BraidReduction.Reached word) := do
  if eFits : e.enter ≤ n then
    if xFits : e.exit ≤ n then
      let afterEntry := word.drop e.enter
      let inner := afterEntry.take e.middle
      let atExit := afterEntry.drop e.middle
      let rest := atExit.drop e.exit
      if starts : word.take e.enter = low e.enter eFits then
        if ends : atExit.take e.exit = inverse (low e.exit xFits) then
          if good : inner.all (fun c => decide (0 < c.index.val)) = true then
            let reach := rotateInterval e.enter e.exit eFits xFits inner
              (fun c hc => of_decide_eq_true (List.all_eq_true.mp good c hc))
            return ⟨inverse (high e.enter eFits) ++ inner.map lowerGap ++ high e.exit xFits ++ rest, by
              have shape : low e.enter eFits ++ inner ++ inverse (low e.exit xFits) ++ rest = word := by
                rw [← starts,← ends]
                simp only [inner,rest,atExit,afterEntry,List.append_assoc,List.take_append_drop]
              have step := (reach.context [] rest).markov
              simp only [List.nil_append] at step
              exact shape ▸ step⟩
          else none
        else none
      else none
    else none
  else none

/-- Replay without needing the underlying rectangle. All acceptance
conditions refer to the current braid word. -/
def apply (word : BraidWord n) (e : Edit) : Option (BraidReduction.Reached word) := do
  let front := cycle word e.cut
  let pushed ← moveAtBeginning front.target e
  let back := cycle pushed.target e.restore
  return ⟨back.target,front.sound.trans (pushed.sound.trans back.sound)⟩

private def raiseGap (c : Crossing n) : Option (Crossing n) :=
  if fits : c.index.val+1 < n then some ⟨⟨c.index.val+1,fits⟩,c.sign⟩ else none

private theorem raiseGap_sound {c d : Crossing n} (found : raiseGap c = some d) :
    lowerGap d = c ∧ 0 < d.index.val := by
  unfold raiseGap at found
  split at found
  · rename_i fits
    obtain rfl := Option.some.inj found
    exact ⟨rfl,by simp⟩
  · cases found

private theorem raiseWord_sound {word raised : BraidWord n} (found : word.mapM raiseGap = some raised) :
    raised.map lowerGap = word ∧ ∀ c ∈ raised, 0 < c.index.val := by
  induction word generalizing raised with
  | nil =>
    have h : raised = [] := by simpa using found.symm
    simp [h]
  | cons c rest ih =>
    cases head : raiseGap c with
    | none => simp [List.mapM_cons,head] at found
    | some d =>
      cases tail : rest.mapM raiseGap with
      | none => simp [List.mapM_cons,head,tail] at found
      | some moved =>
        have h : d :: moved = raised := by simpa [List.mapM_cons,head,tail] using found
        subst raised
        obtain ⟨headEq,headPos⟩ := raiseGap_sound head
        obtain ⟨tailEq,tailPos⟩ := ih tail
        simp only [List.map_cons,headEq,tailEq,true_and]
        intro x hx
        rcases List.mem_cons.mp hx with same | later
        · exact same ▸ headPos
        · exact tailPos x later

private def undoAtBeginning (word : BraidWord n) (e : Edit) : Option (BraidReduction.Reached word) := do
  if eFits : e.enter ≤ n then
    if xFits : e.exit ≤ n then
      let afterEntry := word.drop (n-e.enter)
      let inner := afterEntry.take e.middle
      let atExit := afterEntry.drop e.middle
      let rest := atExit.drop (n-e.exit)
      if starts : word.take (n-e.enter) = inverse (high e.enter eFits) then
        if ends : atExit.take (n-e.exit) = high e.exit xFits then
          match found : inner.mapM raiseGap with
          | none => none
          | some raised =>
            have ⟨same,good⟩ := raiseWord_sound found
            let reach := (rotateInterval e.enter e.exit eFits xFits raised good).symm
            return ⟨low e.enter eFits ++ raised ++ inverse (low e.exit xFits) ++ rest, by
              have shape : inverse (high e.enter eFits) ++ inner ++ high e.exit xFits ++ rest = word := by
                rw [← starts,← ends]
                simp only [inner,rest,atExit,afterEntry,List.append_assoc,List.take_append_drop]
              have step := (reach.context [] rest).markov
              simp only [List.nil_append,same] at step
              exact shape ▸ step⟩
        else none
      else none
    else none
  else none

/-- Replay the row transfer in the opposite direction. -/
def undo (word : BraidWord n) (e : Edit) : Option (BraidReduction.Reached word) := do
  let front := cycle word (word.length-e.restore)
  let pulled ← undoAtBeginning front.target e
  let back := cycle pulled.target (pulled.target.length-e.cut)
  return ⟨back.target,front.sound.trans (pulled.sound.trans back.sound)⟩

private def moveWords (word : BraidWord n) (e : Edit) : Option (BraidWord n) :=
  if eFits : e.enter ≤ n then
    if xFits : e.exit ≤ n then
      let inner := (word.drop e.enter).take e.middle
      let atExit := (word.drop e.enter).drop e.middle
      if word.take e.enter = low e.enter eFits ∧ atExit.take e.exit = inverse (low e.exit xFits) ∧
          inner.all (fun c => decide (0 < c.index.val)) = true then
        some (inverse (high e.enter eFits) ++ inner.map lowerGap ++ high e.exit xFits ++ atExit.drop e.exit)
      else none
    else none
  else none

private theorem moveWords_eq (word : BraidWord n) (e : Edit) :
    moveWords word e = (moveAtBeginning word e).map BraidReduction.Reached.target := by
  by_cases eFits : e.enter ≤ n
  · by_cases xFits : e.exit ≤ n
    · by_cases starts : word.take e.enter = low e.enter eFits
      · by_cases ends : (word.drop (e.enter+e.middle)).take e.exit = inverse (low e.exit xFits)
        · by_cases good : ((word.drop e.enter).take e.middle).all (fun c => decide (0 < c.index.val)) = true <;>
            simp [moveWords,moveAtBeginning,eFits,xFits,starts,ends,good]
        · simp [moveWords,moveAtBeginning,eFits,xFits,starts,ends]
      · simp [moveWords,moveAtBeginning,eFits,xFits,starts]
    · simp [moveWords,moveAtBeginning,eFits,xFits]
  · simp [moveWords,moveAtBeginning,eFits]

private def undoWordsAtBeginning (word : BraidWord n) (e : Edit) : Option (BraidWord n) := do
  if eFits : e.enter ≤ n then
    if xFits : e.exit ≤ n then
      let inner := (word.drop (n-e.enter)).take e.middle
      let atExit := (word.drop (n-e.enter)).drop e.middle
      if word.take (n-e.enter) = inverse (high e.enter eFits) ∧ atExit.take (n-e.exit) = high e.exit xFits then
        let raised ← inner.mapM raiseGap
        return low e.enter eFits ++ raised ++ inverse (low e.exit xFits) ++ atExit.drop (n-e.exit)
      else none
    else none
  else none

private theorem undoWordsAtBeginning_eq (word : BraidWord n) (e : Edit) :
    undoWordsAtBeginning word e = (undoAtBeginning word e).map BraidReduction.Reached.target := by
  by_cases eFits : e.enter ≤ n
  · by_cases xFits : e.exit ≤ n
    · by_cases starts : word.take (n-e.enter) = inverse (high e.enter eFits)
      · by_cases ends : (word.drop (n-e.enter+e.middle)).take (n-e.exit) = high e.exit xFits
        · cases found : ((word.drop (n-e.enter)).take e.middle).mapM raiseGap <;>
            simp [undoWordsAtBeginning,undoAtBeginning,eFits,xFits,starts,ends,found] <;>
            split <;> simp_all
        · simp [undoWordsAtBeginning,undoAtBeginning,eFits,xFits,starts,ends]
      · simp [undoWordsAtBeginning,undoAtBeginning,eFits,xFits,starts]
    · simp [undoWordsAtBeginning,undoAtBeginning,eFits,xFits]
  · simp [undoWordsAtBeginning,undoAtBeginning,eFits]

private def turn (word : BraidWord n) (cut : Nat) : BraidWord n :=
  word.drop cut ++ word.take cut

/-- Evaluate a row transfer using its two endpoint stairs and the intervening word. -/
def applyWords (word : BraidWord n) (e : Edit) : Option (BraidWord n) :=
  (moveWords (turn word e.cut) e).map (fun v => turn v e.restore)

theorem applyWords_eq (word : BraidWord n) (e : Edit) :
    applyWords word e = (apply word e).map BraidReduction.Reached.target := by
  cases found : moveAtBeginning (turn word e.cut) e <;>
    unfold turn at found <;>
    simp [applyWords,moveWords_eq,apply,cycle,turn,found] <;> rfl

/-- Evaluate the inverse row transfer using only the word data. -/
def undoWords (word : BraidWord n) (e : Edit) : Option (BraidWord n) :=
  (undoWordsAtBeginning (turn word (word.length-e.restore)) e).map
    (fun v => turn v (v.length-e.cut))

theorem undoWords_eq (word : BraidWord n) (e : Edit) :
    undoWords word e = (undo word e).map BraidReduction.Reached.target := by
  cases found : undoAtBeginning (turn word (word.length-e.restore)) e <;>
    unfold turn at found <;>
    simp [undoWords,undoWordsAtBeginning_eq,undo,cycle,turn,found] <;> rfl

def replay (word : BraidWord n) : List Edit → Option (BraidReduction.Reached word)
  | [] => some ⟨word,.refl _⟩
  | edit :: edits => do
    let first ← apply word edit
    let rest ← replay first.target edits
    return ⟨rest.target,first.sound.trans rest.sound⟩

def check (source target : BraidWord n) (edits : List Edit) : Bool :=
  (replay source edits).any fun r => decide (r.target = target)

theorem check_sound {source target : BraidWord n} {edits : List Edit}
    (checked : check source target edits = true) : MarkovEquivalent ⟨n,source⟩ ⟨n,target⟩ := by
  cases run : replay source edits with
  | none => simp [check,run] at checked
  | some result =>
    have same : result.target = target := by simpa [check,run] using checked
    exact same ▸ result.sound

end Jones.BraidRowRotation
