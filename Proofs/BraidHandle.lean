import Proofs.SignedArtinMoves

/-! A braid handle is a pair of inverse crossings with one adjacent gap and
distant crossings between them. The expansion is a sequence of Artin moves. -/

namespace Jones.BraidHandle

open SignedArtin

local infix:50 " ≈ₐ " => Equivalent

private abbrev far (i j : Fin n) : Prop := i.val+1 < j.val ∨ j.val+1 < i.val

private theorem conjugate_neighbor (i j : Fin n) (s t : Sign)
    (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val) :
    ([⟨i,s⟩,⟨j,t⟩,⟨i,s.flip⟩] : BraidWord n) ≈ₐ [⟨j,s.flip⟩,⟨i,t⟩,⟨j,s⟩] := by
  cases s <;> cases t
  · exact braid_signed_right i j .positive .negative adjacent
  · exact (braid_signed_right j i .negative .positive adjacent.symm).symm
  · exact (braid_signed_right j i .positive .negative adjacent.symm).symm
  · exact braid_signed_right i j .negative .positive adjacent

private def expandLetter (i j : Fin n) (s : Sign) (c : Crossing n) : BraidWord n :=
  if c.index = j then [⟨j,s.flip⟩,⟨i,c.sign⟩,⟨j,s⟩] else [c]

private theorem conjugate_letter (i j : Fin n) (s : Sign) (c : Crossing n)
    (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val) (allowed : c.index = j ∨ far i c.index) :
    ([⟨i,s⟩,c,⟨i,s.flip⟩] : BraidWord n) ≈ₐ expandLetter i j s c := by
  by_cases same : c.index = j
  · obtain ⟨k,t⟩ := c
    change k = j at same
    subst k
    simpa [expandLetter] using conjugate_neighbor i j s t adjacent
  · rw [expandLetter, ite_eq_right same]
    exact ((commute_signed i c.index s c.sign (allowed.resolve_left same)).context [] [⟨i,s.flip⟩]).trans
      (.step (.context [c] [] (.cancel i s)))

private theorem expand_handle (i j : Fin n) (s : Sign) (body : BraidWord n)
    (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val)
    (allowed : ∀ c ∈ body, c.index = j ∨ far i c.index) :
    [⟨i,s⟩] ++ body ++ [⟨i,s.flip⟩] ≈ₐ body.flatMap (expandLetter i j s) := by
  induction body with
  | nil => exact .step (.cancel i s)
  | cons c rest ih =>
    have head := conjugate_letter i j s c adjacent (allowed _ List.mem_cons_self)
    have tail := ih (fun d hd => allowed d (List.mem_cons_of_mem _ hd))
    let a : Crossing n := ⟨i,s⟩
    let a' : Crossing n := ⟨i,s.flip⟩
    have split : ([a,c] ++ rest ++ [a']) ≈ₐ [a,c,a'] ++ ([a] ++ rest ++ [a']) := by
      have insert := Equivalent.step (.context [a,c] (rest ++ [a']) (.cancel i s.flip))
      have twice : s.flip.flip = s := by cases s <;> rfl
      simpa only [a,a',twice,List.append_assoc,List.cons_append,List.nil_append] using insert.symm
    calc
      _ ≈ₐ [a,c,a'] ++ ([a] ++ rest ++ [a']) := split
      _ ≈ₐ expandLetter i j s c ++ ([a] ++ rest ++ [a']) := by
        simpa only [List.nil_append] using head.context [] ([a] ++ rest ++ [a'])
      _ ≈ₐ _ := by
        simpa only [List.flatMap_cons,List.append_nil] using tail.context (expandLetter i j s c) []

/-- Rotate to the indicated crossing and expand the handle there. The adjacent
gap is zero-based, and `inside` counts the crossings between the inverse pair. -/
def expandAt (b : Braid) (cut inside neighbor : Nat) :
    Option {target : Braid // MarkovEquivalent b target} := do
  let word := b.word.drop cut ++ b.word.take cut
  let a ← word.head?
  if h : neighbor < b.gaps then
    let j : Fin b.gaps := ⟨neighbor,h⟩
    if adjacent : a.index.val+1 = j.val ∨ j.val+1 = a.index.val then
      let body := (word.drop 1).take inside
      let rest := word.drop (inside+2)
      if shape : word = [a] ++ body ++ [⟨a.index,a.sign.flip⟩] ++ rest then
        if good : (body.all (fun c => decide (c.index = j ∨ far a.index c.index))) = true then
          have move := expand_handle a.index j a.sign body adjacent
            (fun c hc => of_decide_eq_true (List.all_eq_true.mp good c hc))
          have cyclic : MarkovEquivalent b ⟨b.gaps,word⟩ := by
            have step := MarkovStep.cycle (b.word.take cut) (b.word.drop cut)
            rw [List.take_append_drop] at step
            exact .step step
          return ⟨⟨b.gaps,body.flatMap (expandLetter a.index j a.sign) ++ rest⟩,
            cyclic.trans (by
              change MarkovEquivalent ⟨b.gaps,word⟩ _
              rw [shape]
              have a_eq : (⟨a.index,a.sign⟩ : Crossing b.gaps) = a := by cases a; rfl
              simpa [a_eq] using (move.context [] rest).markov)⟩
        else none
      else none
    else none
  else none

end Jones.BraidHandle
