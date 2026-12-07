import Proofs.SignedArtinMoves

/-! Bounded word reversing for checked equivalence and conjugacy of signed braid words. -/

namespace Jones.SignedArtin.WordReversing

private def p (i : Fin n) : Crossing n := ⟨i,.positive⟩
private def m (i : Fin n) : Crossing n := ⟨i,.negative⟩

private theorem rightAdjacent (i j : Fin n) (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val) :
    Equivalent [m i,p j] [p j,p i,m j,m i] := by
  have pair : Equivalent [m i,p j,p i,m i] [m i,p j] :=
    .step (.context [m i,p j] [] (.cancel i .positive))
  have braid : Equivalent [m i,p j,p i,m i] [p j,p i,m j,m i] := by
    simpa [p,m] using (braid_signed_right j i .positive .negative adjacent.symm).symm.context [] [m i]
  exact pair.symm.trans braid

private theorem leftAdjacent (i j : Fin n) (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val) :
    Equivalent [p i,m j] [m j,m i,p j,p i] := by
  have pair : Equivalent [p i,m j,m i,p i] [p i,m j] :=
    .step (.context [p i,m j] [] (.cancel i .negative))
  have braid : Equivalent [p i,m j,m i,p i] [m j,m i,p j,p i] := by
    simpa [p,m] using (braid_signed_right j i .negative .positive adjacent.symm).symm.context [] [p i]
  exact pair.symm.trans braid

private structure Reached (source : BraidWord n) where
  word : BraidWord n
  sound : Equivalent source word

private def swapPair (a b : Crossing n)
    (distinct : a.index ≠ b.index) :
    PSum (a.sign = .negative ∧ b.sign = .positive)
      (a.sign = .positive ∧ b.sign = .negative) → Reached [a,b] :=
  fun signs =>
    if apart : a.index.val+1 < b.index.val ∨ b.index.val+1 < a.index.val then
      ⟨[b,a],commute_signed a.index b.index a.sign b.sign apart⟩
    else
      have adjacent : a.index.val+1 = b.index.val ∨ b.index.val+1 = a.index.val := by
        have ne : a.index.val ≠ b.index.val := fun eq => distinct (Fin.ext eq)
        omega
      match signs with
      | .inl ⟨first,second⟩ => ⟨[p b.index,p a.index,m b.index,m a.index],by
          obtain ⟨i,s⟩ := a
          obtain ⟨j,t⟩ := b
          change s = .negative at first
          change t = .positive at second
          subst s; subst t
          exact rightAdjacent i j adjacent⟩
      | .inr ⟨first,second⟩ => ⟨[m b.index,m a.index,p b.index,p a.index],by
          obtain ⟨i,s⟩ := a
          obtain ⟨j,t⟩ := b
          change s = .positive at first
          change t = .negative at second
          subst s; subst t
          exact leftAdjacent i j adjacent⟩

private def pairStep (right : Bool) (a b : Crossing n) : Option (Reached [a,b]) :=
  if cancel : b = ⟨a.index,a.sign.flip⟩ then
    some ⟨[],by subst b; exact .step (.cancel a.index a.sign)⟩
  else
    if different : a.index ≠ b.index then
      if right then
        if signs : a.sign = .negative ∧ b.sign = .positive then
          some (swapPair a b different (.inl signs))
        else none
      else
        if signs : a.sign = .positive ∧ b.sign = .negative then
          some (swapPair a b different (.inr signs))
        else none
    else none

private def step (right : Bool) : (w : BraidWord n) → Option (Reached w)
  | [] => none
  | a :: tail =>
    match eq : tail with
    | [] => none
    | b :: rest =>
      match pairStep right a b with
      | some edit => some ⟨edit.word ++ rest,by simpa using edit.sound.context [] rest⟩
      | none => (step right tail).map fun path =>
          ⟨a :: path.word,by simpa [eq] using path.sound.context [a] []⟩

private def sweep (right : Bool) (limit : Nat) : Nat → (w : BraidWord n) → Reached w
  | 0, w => ⟨w,.refl _⟩
  | fuel+1, w =>
    if w.length > limit then ⟨w,.refl _⟩
    else match step right w with
      | none => ⟨w,.refl _⟩
      | some path =>
        let next := sweep right limit fuel path.word
        ⟨next.word,path.sound.trans next.sound⟩

private def difference (fuel limit : Nat) (u v : BraidWord n) : Reached (inverse v ++ u) :=
  let first := sweep true limit fuel (inverse v ++ u)
  let second := sweep false limit fuel first.word
  ⟨second.word,first.sound.trans second.sound⟩

/-- Certify equality by reversing the difference to the empty word. -/
def check (fuel limit : Nat) (u v : BraidWord n) : Bool :=
  (difference fuel limit u v).word.isEmpty

theorem check_sound (fuel limit : Nat) (u v : BraidWord n) (accepted : check fuel limit u v = true) :
    Equivalent u v := by
  have empty : (difference fuel limit u v).word = [] := List.isEmpty_iff.mp accepted
  have reduced : Equivalent (inverse v ++ u) [] := empty ▸ (difference fuel limit u v).sound
  have insert : Equivalent u ((v ++ inverse v) ++ u) := by
    simpa using ((append_inverse_cancel v).context [] u).symm
  exact insert.trans (by simpa [List.append_assoc] using reduced.context v [])

-- A rewrite can enable a new step immediately before its position, so back up one letter.
private def scan (right : Bool) : Nat → BraidWord n → BraidWord n → BraidWord n
  | 0, passed, rest => passed.reverse ++ rest
  | fuel+1, passed, a :: b :: rest =>
    match (pairStep right a b).map (·.word) with
    | none => scan right fuel (a :: passed) (b :: rest)
    | some replacement =>
      match passed with
      | [] => scan right fuel [] (replacement ++ rest)
      | p :: ps => scan right fuel ps (p :: (replacement ++ rest))
  | _+1, passed, rest => passed.reverse ++ rest

private theorem scan_sound (right : Bool) (fuel : Nat) (passed rest : BraidWord n) :
    Equivalent (passed.reverse ++ rest) (scan right fuel passed rest) := by
  induction fuel generalizing passed rest with
  | zero => exact .refl _
  | succ fuel ih =>
    rcases rest with _ | ⟨a,_ | ⟨b,rest⟩⟩
    · exact .refl _
    · exact .refl _
    simp only [scan]
    cases h : pairStep right a b with
    | none => simpa [h,List.reverse_cons,List.append_assoc] using ih (a :: passed) (b :: rest)
    | some step =>
      have rewrite := step.sound.context passed.reverse rest
      cases passed with
      | nil => simpa [h] using rewrite.trans (by simpa using ih [] (step.word ++ rest))
      | cons p ps =>
        simpa [h,List.reverse_cons,List.append_assoc] using rewrite.trans
          (by simpa [List.reverse_cons,List.append_assoc] using ih ps (p :: (step.word ++ rest)))

/-- Certify equality by reversing the difference while retaining the scanned prefix. -/
def checkScan (fuel : Nat) (u v : BraidWord n) : Bool :=
  (scan false fuel [] (scan true fuel [] (inverse v ++ u))).isEmpty

theorem checkScan_sound (fuel : Nat) (u v : BraidWord n) (accepted : checkScan fuel u v = true) :
    Equivalent u v := by
  let w := scan true fuel [] (inverse v ++ u)
  have empty : scan false fuel [] w = [] := List.isEmpty_iff.mp accepted
  have first : Equivalent (inverse v ++ u) w := by simpa using scan_sound true fuel [] (inverse v ++ u)
  have second := scan_sound false fuel [] w
  rw [empty] at second
  have insert : Equivalent u ((v ++ inverse v) ++ u) := by
    simpa using ((append_inverse_cancel v).context [] u).symm
  exact insert.trans (by simpa [List.append_assoc] using (first.trans second).context v [])

/-- Conjugation preserves the Markov equivalence class. -/
theorem conjugate_markov (u byWord : BraidWord n) :
    MarkovEquivalent ⟨n,byWord ++ u ++ inverse byWord⟩ ⟨n,u⟩ := by
  have cycle : MarkovEquivalent ⟨n,byWord ++ u ++ inverse byWord⟩ ⟨n,u ++ (inverse byWord ++ byWord)⟩ := by
    simpa only [List.append_assoc] using MarkovEquivalent.step (.cycle byWord (u ++ inverse byWord))
  have cancel : Equivalent (u ++ (inverse byWord ++ byWord)) u := by
    simpa using (inverse_append_cancel byWord).context u []
  exact cycle.trans cancel.markov

/-- An Artin certificate for a conjugate yields an equivalence of closed braids. -/
theorem conjugate_check_sound (fuel limit : Nat) (u v byWord : BraidWord n)
    (accepted : check fuel limit (byWord ++ u ++ inverse byWord) v = true) :
    MarkovEquivalent ⟨n,u⟩ ⟨n,v⟩ :=
  (conjugate_markov u byWord).symm.trans (check_sound _ _ _ _ accepted).markov

end Jones.SignedArtin.WordReversing
