import Proofs.SingletonWidthReduction

/-! Executable Markov replay for a generator occurring exactly once. -/

namespace Jones.SingletonCut

private def unliftWord (offset width : Nat) (w : BraidWord n) : BraidWord width :=
  w.filterMap fun c =>
    let index := c.index.val - offset
    if h : index < width then some ⟨⟨index,h⟩,c.sign⟩ else none

private theorem unliftWord_lift (offset width : Nat) (fits : offset + width ≤ n)
    (w : BraidWord width) : unliftWord offset width (w.map (liftCrossing offset fits)) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have bound := c.index.isLt
    simp only [List.map_cons, unliftWord, List.filterMap_cons] at ih ⊢
    rw [ih]
    simp [liftCrossing, ResolutionColumnInterval.liftRow, bound]

private def collapseIntervals (left right : Nat) (rest : BraidWord (left+right+1)) : Braid :=
  overlap (unliftWord 0 left (GeneratorCut.lower left rest))
    (unliftWord (left+1) right (GeneratorCut.upper left rest))

private theorem collapseIntervals_sound (front back : BraidWord (left+right+1)) (s : Sign)
    (once : ∀ d ∈ back ++ front, d.index.val ≠ left) :
    MarkovEquivalent ⟨left+right+1,front ++ ⟨seam left right,s⟩ :: back⟩
      (collapseIntervals left right (back ++ front)) := by
  obtain ⟨low,high,hl,hh⟩ := unshift_intervals (left := left) (right := right) (back ++ front)
  have move := GeneratorCut.group_singleton front back ⟨seam left right,s⟩ once
  dsimp only [seam] at move
  rw [← hl, ← hh] at move
  have next := word_markov_overlap s low high
  exact move.1.trans (by
    simpa only [collapseIntervals, ← hl, ← hh, unliftWord_lift, word, seam] using next)

private def collapseAround (front back : BraidWord n) (c : Crossing n)
    (once : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val) :
    {target : Braid // MarkovEquivalent ⟨n,front ++ c :: back⟩ target} := by
  obtain ⟨⟨cut,bound⟩,s⟩ := c
  dsimp only at once
  generalize rightEq : n-(cut+1) = right
  have width : n = cut+right+1 := by omega
  subst n
  exact ⟨collapseIntervals cut right (back ++ front), collapseIntervals_sound front back s once⟩

/-- Collapse the generator of the indicated zero-based crossing if it occurs only there. -/
def collapseAt (b : Braid) (position : Nat) : Option {target : Braid // MarkovEquivalent b target} :=
  match b with
  | ⟨n,w⟩ =>
    if inside : position < w.length then
      let c := w[position]
      let front := w.take position
      let back := w.drop (position+1)
      if checked : (back ++ front).all (fun d => decide (d.index.val ≠ c.index.val)) = true then
        let next := collapseAround front back c (fun d member => of_decide_eq_true
          (List.all_eq_true.mp checked d member))
        some ⟨next.val, by
          have split : front ++ c :: back = w := by
            change w.take position ++ w[position] :: w.drop (position+1) = w
            rw [← List.drop_eq_getElem_cons inside, List.take_append_drop]
          change MarkovEquivalent ⟨n,w⟩ next.val
          rw [← split]
          exact next.property⟩
      else none
    else none

end Jones.SingletonCut
