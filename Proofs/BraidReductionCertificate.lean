import Proofs.SignedArtinMoves

/-!
# Checked shortening moves for small closed braid searches

A cyclic permutation can precede a free cancellation, a right Markov
destabilization, or a length-preserving Artin rewrite. A successful search
carries a proof of Markov equivalence in the challenge model.
-/

namespace Jones.BraidReduction

private structure Move (b : Braid) where
  next : Braid
  sound : MarkovEquivalent b next
  via : List Braid

/-- A trace of intermediate braid words and a proof of their initial
braid's Markov equivalence to the unknot. -/
structure Certificate (b : Braid) where
  trace : List Braid
  sound : IsUnknot b

private def tryCancel : (word : BraidWord n) → Option (Move ⟨n, word⟩)
  | c :: c' :: tail =>
    if h : c' = ⟨c.index, c.sign.flip⟩ then
      some ⟨⟨n, tail⟩, by
        subst c'
        exact .step (.artin (.context [] tail (.cancel c.index c.sign))), []⟩
    else none
  | _ => none

private def narrow : (word : BraidWord (n + 1)) →
    Option {small : BraidWord n // small.map Crossing.widen = word}
  | [] => some ⟨[], rfl⟩
  | c :: tail =>
    if h : c.index.val < n then
      match narrow tail with
      | none => none
      | some ⟨small, eq⟩ =>
        some ⟨⟨⟨c.index.val, h⟩, c.sign⟩ :: small, by
          have same : Crossing.widen ⟨⟨c.index.val, h⟩, c.sign⟩ = c := by
            cases c with
            | mk i s =>
              have indexEq : (Fin.mk i.val h).castSucc = i := Fin.ext rfl
              simp [Crossing.widen, indexEq]
          simp only [List.map_cons, same, eq]⟩
    else none

private def tryDestabilize : {n : Nat} → (word : BraidWord n) → Option (Move ⟨n, word⟩)
  | 0, _ => none
  | n + 1, word =>
    match last : word.getLast? with
    | none => none
    | some c =>
      if h : c.index = Fin.last n then
        match narrow word.dropLast with
        | none => none
        | some ⟨small, eq⟩ =>
          some ⟨⟨n, small⟩, by
            obtain ⟨tail, rfl⟩ := List.getLast?_eq_some_iff.mp last
            simp only [List.dropLast_concat] at eq
            have crossingEq : c = ⟨Fin.last n, c.sign⟩ := by cases c; simp_all
            exact .symm (.step (eq ▸ crossingEq ▸ MarkovStep.stabilize small c.sign)), []⟩
      else none

private def tryCommute : (word : BraidWord n) → Option (Move ⟨n, word⟩)
  | c :: d :: tail =>
    if apart : c.index.val + 1 < d.index.val ∨ d.index.val + 1 < c.index.val then
      some ⟨⟨n, d :: c :: tail⟩,
        ((SignedArtin.commute_signed c.index d.index c.sign d.sign apart).context [] tail).markov, []⟩
    else none
  | _ => none

private def tryBraid : (word : BraidWord n) → Option (Move ⟨n, word⟩)
  | c :: d :: e :: tail =>
    if same : e.index = c.index then
      if adjacent : c.index.val + 1 = d.index.val ∨ d.index.val + 1 = c.index.val then
        (SignedArtin.braidReplacement c.index d.index c.sign d.sign e.sign adjacent).map
          fun ⟨replacement, sound⟩ => ⟨⟨n, replacement ++ tail⟩, by
            have third : (⟨c.index, e.sign⟩ : Crossing n) = e := by cases e; simp_all
            simpa only [List.nil_append, third, List.cons_append] using (sound.context [] tail).markov, []⟩
      else none
    else none
  | _ => none

private def atCuts (b : Braid)
    (attempts : (word : BraidWord b.gaps) → List (Option (Move ⟨b.gaps, word⟩))) : List (Move b) :=
  (List.range b.word.length).flatMap fun k =>
    let front := b.word.take k
    let back := b.word.drop k
    let rotated := back ++ front
    have cycle : MarkovEquivalent b ⟨b.gaps, rotated⟩ := by
      have move := MarkovStep.cycle front back
      rw [show front ++ back = b.word from List.take_append_drop k b.word] at move
      cases b
      exact .step move
    (attempts rotated).filterMap fun attempt =>
      attempt.map fun move =>
        ⟨move.next, .trans cycle move.sound,
          (if k = 0 then move.via else ⟨b.gaps, rotated⟩ :: move.via)⟩

private theorem eq_unknot_of_no_gaps (b : Braid) (h : b.gaps = 0) : b = unknot := by
  obtain ⟨gaps, word⟩ := b
  change gaps = 0 at h
  subst gaps
  cases word with
  | nil => rfl
  | cons c _ => exact Fin.elim0 c.index

private def terminal (b : Braid) : Option (Certificate b) :=
  if h : b.gaps = 0 then
    some ⟨[], eq_unknot_of_no_gaps b h ▸ MarkovEquivalent.refl unknot⟩
  else none

private def search {Finish : Braid → Type}
    (stop : (b : Braid) → Option (Finish b))
    (prepend : {b : Braid} → (move : Move b) → Finish move.next → Finish b) :
    (fuel edits : Nat) → (b : Braid) → Option (Finish b)
  | 0, _, b => stop b
  | k + 1, edits, b => (stop b).orElse fun _ =>
    let extend (remaining : Nat) (move : Move b) : Option (Finish b) :=
      (search stop prepend k remaining move.next).map (prepend move)
    ((atCuts b fun word => [tryCancel word, tryDestabilize word]).findSome? (extend edits)).orElse
      fun _ => match edits with
        | 0 => none
        | extra + 1 => (atCuts b fun word => [tryCommute word, tryBraid word]).findSome? (extend extra)

/-- Search up to `fuel` steps, allowing at most `edits` length-preserving
Artin rewrites along each branch. Each step can start with a cyclic permutation. -/
def certify : (fuel edits : Nat) → (b : Braid) → Option (Certificate b) :=
  search terminal fun move tail =>
    ⟨move.via ++ move.next :: tail.trace, .trans move.sound tail.sound⟩

/-- A verified reduction to a braid satisfying a supplied Boolean test. -/
structure ReductionTo (goal : Braid → Bool) (b : Braid) where
  reached : Braid
  sound : MarkovEquivalent b reached
  accept : goal reached = true

/-- Search for a representative that passes the supplied test. -/
def reduceTo (goal : Braid → Bool) : (fuel edits : Nat) → (b : Braid) → Option (ReductionTo goal b) :=
  search (fun b => if h : goal b = true then some ⟨b,.refl b,h⟩ else none)
    (fun move tail => ⟨tail.reached,.trans move.sound tail.sound,tail.accept⟩)

end Jones.BraidReduction
