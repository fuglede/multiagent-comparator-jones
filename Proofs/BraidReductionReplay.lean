import Proofs.SignedArtinMoves

/-!
# Replay of fixed-width Markov certificates

A crossing can be brought to the front through preceding distant
crossings. A certificate uses this operation to expose up to three
crossings for a signed Artin move, or one crossing for a cycle.
-/

namespace Jones.BraidReduction

open SignedArtin

/-- Positions are zero based. For several exposures in one edit, each
position is in the word with the earlier exposed crossings deleted. -/
inductive Edit (n : Nat) where
  | cycle (length : Nat)
  | exposeCycle (position : Nat)
  | braid (first second third : Nat)
  | cancel (first second : Nat)
  | insert (index : Fin n) (sign : Sign)

private structure Exposure (word : BraidWord n) where
  crossing : Crossing n
  rest : BraidWord n
  sound : Equivalent word (crossing :: rest)

private def expose (n : Nat) : (position : Nat) → (word : BraidWord n) → Option (Exposure word)
  | _, [] => none
  | 0, c :: tail => some ⟨c,tail,.refl _⟩
  | k+1, c :: tail => do
    let ⟨d,rest,move⟩ ← expose n k tail
    if far : c.index.val+1 < d.index.val ∨ d.index.val+1 < c.index.val then
      let swap := commute_signed c.index d.index c.sign d.sign far
      some ⟨d,c :: rest,by
        have start : Equivalent (c :: tail) (c :: d :: rest) := by
          simpa only [List.append_nil,List.singleton_append] using move.context [c] []
        exact start.trans (swap.context [] rest)⟩
    else none

private structure Reached (word : BraidWord n) where
  target : BraidWord n
  sound : MarkovEquivalent ⟨n,word⟩ ⟨n,target⟩

private def perform (word : BraidWord n) : Edit n → Option (Reached word)
  | .cycle length =>
    some ⟨word.drop length ++ word.take length,by
      have move := MarkovStep.cycle (word.take length) (word.drop length)
      rw [List.take_append_drop] at move
      exact .step move⟩
  | .exposeCycle position => do
    let ⟨c,rest,move⟩ ← expose n position word
    return ⟨rest ++ [c],move.markov.trans (.step (.cycle [c] rest))⟩
  | .braid first second third => do
    let ⟨a,afterFirst,moveA⟩ ← expose n first word
    let ⟨b,afterSecond,moveB⟩ ← expose n second afterFirst
    let ⟨c,rest,moveC⟩ ← expose n third afterSecond
    if same : c.index = a.index then
      if adjacent : a.index.val+1 = b.index.val ∨ b.index.val+1 = a.index.val then do
        let ⟨replacement,rewrite⟩ ← braidReplacement a.index b.index a.sign b.sign c.sign adjacent
        return ⟨replacement ++ rest,by
          have h : (⟨a.index,c.sign⟩ : Crossing n) = c := by cases c; simp_all
          have secondMove : Equivalent (a :: afterFirst) (a :: b :: afterSecond) := by
            simpa using moveB.context [a] []
          have thirdMove : Equivalent (a :: b :: afterSecond) (a :: b :: c :: rest) := by
            simpa using moveC.context [a,b] []
          have endMove : Equivalent (a :: b :: c :: rest) (replacement ++ rest) := by
            simpa only [h,List.nil_append,List.cons_append] using rewrite.context [] rest
          exact (moveA.trans (secondMove.trans (thirdMove.trans endMove))).markov⟩
      else none
    else none
  | .cancel first second => do
    let ⟨a,rest,moveA⟩ ← expose n first word
    let ⟨b,rest,moveB⟩ ← expose n second rest
    if h : b = ⟨a.index,a.sign.flip⟩ then
      some ⟨rest,by
        have exposePair := moveA.trans (by
          simpa only [List.append_nil,List.singleton_append] using moveB.context [a] [])
        rw [h] at exposePair
        exact exposePair.markov.trans (.step (.artin (.context [] rest (.cancel a.index a.sign))))⟩
    else none
  | .insert index sign =>
    some ⟨[⟨index,sign⟩,⟨index,sign.flip⟩] ++ word,by
      have move := MarkovEquivalent.step (.artin (.context [] word (.cancel index sign)))
      simpa only [List.nil_append] using move.symm⟩

private def run (word : BraidWord n) : List (Edit n) → Option (Reached word)
  | [] => some ⟨word,.refl _⟩
  | edit :: rest => do
    let ⟨next,move⟩ ← perform word edit
    let ⟨target,tail⟩ ← run next rest
    return ⟨target,move.trans tail⟩

/-- The target word of a proposed edit sequence, if all edits apply. -/
def editedWord (source : BraidWord n) (edits : List (Edit n)) : Option (BraidWord n) :=
  (run source edits).map (·.target)

/-- A certificate succeeds when replay reaches the specified target. -/
def check (source target : BraidWord n) (edits : List (Edit n)) : Bool :=
  (run source edits).any fun result => decide (result.target = target)

/-- The checker proves the Markov equivalence whenever it accepts. -/
theorem check_sound {source target : BraidWord n} {edits : List (Edit n)}
    (accepted : check source target edits = true) :
    MarkovEquivalent ⟨n,source⟩ ⟨n,target⟩ := by
  cases h : run source edits with
  | none => simp [check,h] at accepted
  | some result =>
    have same : result.target = target := by simpa [check,h] using accepted
    simpa only [same] using result.sound

/-- Check the result of a fixed-width certificate against a Boolean condition. -/
def checkTo (source : BraidWord n) (goal : BraidWord n → Bool) (edits : List (Edit n)) : Bool :=
  (run source edits).any fun result => goal result.target

/-- An accepted certificate reaches a word satisfying the condition. -/
theorem checkTo_sound {source : BraidWord n} {goal : BraidWord n → Bool} {edits : List (Edit n)}
    (accepted : checkTo source goal edits = true) :
    ∃ target : BraidWord n, MarkovEquivalent ⟨n,source⟩ ⟨n,target⟩ ∧ goal target = true := by
  cases h : run source edits with
  | none => simp [checkTo,h] at accepted
  | some result => exact ⟨result.target,result.sound,by simpa [checkTo,h] using accepted⟩

end Jones.BraidReduction
