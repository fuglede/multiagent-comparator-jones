import Proofs.BraidDualBandReplay
import Proofs.BraidExchange

/-! Rotate the strand positions of a band word and trim a strand that meets
exactly one band. Both operations preserve the closed braid. -/

namespace Jones.BraidDualBand

open SignedArtin SignedBraidStairs

local infix:50 " ≈ₐ " => Equivalent
local infix:50 " ≈ₘ " => MarkovEquivalent
local instance : Trans MarkovEquivalent MarkovEquivalent MarkovEquivalent := ⟨MarkovEquivalent.trans⟩

/-- Move the strand positions backward around their cyclic order. -/
def Factor.rotate (a : Factor n) : Factor n :=
  if h : a.low = 0 then ⟨a.length,n-1-a.length,by have := a.fits; omega,a.sign⟩
  else ⟨a.low-1,a.length,by have := a.fits; omega,a.sign⟩

private theorem rotate_factor (a : Factor n) :
    stair (n := n) 0 n (by omega) .positive ++ a.toWord ≈ₐ
      a.rotate.toWord ++ stair (n := n) 0 n (by omega) .positive := by
  obtain ⟨low,length,fits,s⟩ := a
  by_cases h : low = 0
  · subst low
    exact rotate_band_first length fits s
  · simpa only [Factor.rotate,Factor.toWord,dite_eq_right h] using rotate_band low length fits (by omega) s

private theorem rotate_word (w : List (Factor n)) :
    stair (n := n) 0 n (by omega) .positive ++ expandWord w ≈ₐ
      expandWord (w.map Factor.rotate) ++ stair (n := n) 0 n (by omega) .positive := by
  let delta : BraidWord n := stair 0 n (by omega) .positive
  induction w with
  | nil =>
    change delta ++ [] ≈ₐ [] ++ delta
    simpa only [List.append_nil,List.nil_append] using Equivalent.refl delta
  | cons a tail ih =>
    change delta ++ (a.toWord ++ expandWord tail) ≈ₐ (a.rotate.toWord ++ expandWord (tail.map Factor.rotate)) ++ delta
    calc
      _ ≈ₐ a.rotate.toWord ++ delta ++ expandWord tail := by
        simpa only [List.append_assoc,List.nil_append] using (rotate_factor a).context [] (expandWord tail)
      _ ≈ₐ _ := by
        simpa only [List.append_assoc,List.append_nil] using ih.context a.rotate.toWord []

theorem markov_rotate (w : List (Factor n)) :
    MarkovEquivalent ⟨n,expandWord w⟩ ⟨n,expandWord (w.map Factor.rotate)⟩ := by
  let delta : BraidWord n := stair 0 n (by omega) .positive
  calc
    ⟨n,expandWord w⟩ ≈ₘ ⟨n,(expandWord w ++ inverse delta) ++ delta⟩ := by
      simpa only [List.append_assoc,List.append_nil] using
        ((inverse_append_cancel delta).context (expandWord w) []).markov.symm
    _ ≈ₘ ⟨n,delta ++ (expandWord w ++ inverse delta)⟩ := .step (.cycle _ _)
    _ ≈ₘ ⟨n,expandWord (w.map Factor.rotate) ++ delta ++ inverse delta⟩ := by
      simpa only [List.append_assoc,List.nil_append] using ((rotate_word w).context [] (inverse delta)).markov
    _ ≈ₘ _ := by
      simpa only [List.append_assoc,List.append_nil] using
        ((append_inverse_cancel delta).context (expandWord (w.map Factor.rotate)) []).markov

private def widenFactor (a : Factor n) : Factor (n+1) := ⟨a.low,a.length,by have := a.fits; omega,a.sign⟩

private theorem stair_widen (low count : Nat) (fits : low+count ≤ n) (s : Sign) :
    (stair low count fits s).map Crossing.widen = stair (n := n+1) low count (by omega) s := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp only [stair,List.map_cons,ih (by omega)]
    rfl

private theorem widen_toWord (a : Factor n) : (widenFactor a).toWord = a.toWord.map Crossing.widen := by
  simp only [Factor.toWord,band,List.map_append,List.map_cons,List.map_nil,← inverse_map_widen,
    stair_widen,widenFactor]
  rfl

private theorem expand_widen (w : List (Factor n)) :
    expandWord (w.map widenFactor) = (expandWord w).map Crossing.widen := by
  induction w with
  | nil => rfl
  | cons a tail ih =>
    change (widenFactor a).toWord ++ expandWord (tail.map widenFactor) =
      (a.toWord ++ expandWord tail).map Crossing.widen
    rw [widen_toWord,ih,List.map_append]

private theorem markov_conjugated (p w : BraidWord n) :
    (⟨n,p ++ w ++ inverse p⟩ : Braid) ≈ₘ ⟨n,w⟩ := by
  have cycle := MarkovEquivalent.step (MarkovStep.cycle p (w ++ inverse p))
  have cancel := (inverse_append_cancel p).context w []
  exact (by simpa only [List.append_assoc] using cycle :
    (⟨n,p ++ w ++ inverse p⟩ : Braid) ≈ₘ ⟨n,w ++ inverse p ++ p⟩).trans
      (by simpa only [List.append_assoc,List.append_nil] using cancel.markov)

private theorem markov_trim_end (w : List (Factor n)) (a : Factor (n+1)) (endAt : a.low+a.length = n) :
    (⟨n+1,expandWord (w.map widenFactor ++ [a])⟩ : Braid) ≈ₘ ⟨n,expandWord w⟩ := by
  let u : BraidWord n := stair a.low a.length (by omega) .positive
  let p : BraidWord n := expandWord w
  let last : Crossing (n+1) := ⟨Fin.last n,a.sign⟩
  have endWord : a.toWord = inverse (u.map Crossing.widen) ++ [last] ++ u.map Crossing.widen := by
    unfold Factor.toWord band
    simp only [u,stair_widen]
    have same : (⟨⟨a.low+a.length,a.fits⟩,a.sign⟩ : Crossing (n+1)) = last := by
      unfold last
      exact congrArg (fun i => (⟨i,a.sign⟩ : Crossing (n+1))) (Fin.ext endAt)
    exact congrArg (fun c => inverse (stair a.low a.length (by omega) .positive) ++ [c] ++
      stair a.low a.length (by omega) .positive) same
  have widened : expandWord (w.map widenFactor ++ [a]) =
      p.map Crossing.widen ++ (inverse u).map Crossing.widen ++ [last] ++ u.map Crossing.widen := by
    rw [expandWord_append,expand_widen]
    change p.map Crossing.widen ++ (a.toWord ++ []) = _
    rw [endWord, inverse_map_widen, List.append_nil]
    simp only [List.append_assoc]
  rw [widened]
  calc
    _ ≈ₘ ⟨n+1,(u ++ p ++ inverse u).map Crossing.widen ++ [last]⟩ := by
      simpa only [List.append_assoc,List.map_append] using MarkovEquivalent.step
        (.cycle (p.map Crossing.widen ++ (inverse u).map Crossing.widen ++ [last]) (u.map Crossing.widen))
    _ ≈ₘ ⟨n,u ++ p ++ inverse u⟩ := (MarkovEquivalent.step (.stabilize _ a.sign)).symm
    _ ≈ₘ _ := markov_conjugated u p

private def lowerFactor (a : Factor (n+1)) : Option (Factor n) :=
  if h : a.low+a.length < n then some ⟨a.low,a.length,h,a.sign⟩ else none

private def trimOuter (w : List (Factor (n+1))) (cut : Nat) :
    Option {reduced : List (Factor n) //
      MarkovEquivalent ⟨n+1,expandWord w⟩ ⟨n,expandWord reduced⟩} := do
  let rotated := w.drop (cut+1) ++ w.take (cut+1)
  let a ← rotated.getLast?
  let lower := rotated.dropLast.filterMap lowerFactor
  if bounds : a.low+a.length = n then
    if shape : rotated = lower.map widenFactor ++ [a] then
      have cycle := MarkovStep.cycle (expandWord (w.take (cut+1))) (expandWord (w.drop (cut+1)))
      return ⟨lower,by
        rw [← expandWord_append, List.take_append_drop, ← expandWord_append] at cycle
        change MarkovStep ⟨n+1,expandWord w⟩ ⟨n+1,expandWord rotated⟩ at cycle
        exact (MarkovEquivalent.step cycle).trans (shape.symm ▸ markov_trim_end lower a bounds)⟩
    else none
  else none

private def rotateSteps (steps : Nat) (w : List (Factor n)) : List (Factor n) :=
  Nat.rec w (fun _ current => current.map Factor.rotate) steps

private theorem rotateSteps_sound (steps : Nat) (w : List (Factor n)) :
    MarkovEquivalent ⟨n,expandWord w⟩ ⟨n,expandWord (rotateSteps steps w)⟩ := by
  induction steps with
  | zero => exact .refl _
  | succ k ih => exact ih.trans (markov_rotate (rotateSteps k w))

/-- Put the specified strand last, trim its single band, and restore the
order of the remaining strand positions. An invalid trim returns `none`. -/
def trim (w : List (Factor (n+1))) (strand : Nat) :
    Option {reduced : List (Factor n) //
      MarkovEquivalent ⟨n+1,expandWord w⟩ ⟨n,expandWord reduced⟩} := do
  if strand ≤ n+1 then
    let steps := if strand = n+1 then 0 else strand+1
    let rotated := rotateSteps steps w
    let position ← rotated.findIdx? (fun a => a.low+a.length == n)
    let low ← trimOuter rotated position
    let restore := if strand = n+1 then 0 else n+1-strand
    return ⟨rotateSteps restore low.val,(rotateSteps_sound steps w).trans
      (low.property.trans (rotateSteps_sound restore low.val))⟩
  else none

/-- Exchange the two signs at a strand that meets two bands of opposite
sign. The check compares the expanded word with the ordinary exchange. -/
def exchange (w : List (Factor (n+1))) (strand : Nat) :
    Option {changed : List (Factor (n+1)) //
      MarkovEquivalent ⟨n+1,expandWord w⟩ ⟨n+1,expandWord changed⟩} := do
  if strand ≤ n+1 then
    let steps := if strand = n+1 then 0 else strand+1
    let rotated := rotateSteps steps w
    let word := expandWord rotated
    let [(a,i),(b,j)] := rotated.zipIdx.filter (fun (a,_) => a.low+a.length == n) | none
    let [(_,p),(_,q)] := word.zipIdx.filter (fun (c,_) => c.index.val == n) | none
    let actual ← BraidExchange.exchangeAt word p q
    let changed := (rotated.set i a.inv).set j b.inv
    if same : actual.val = expandWord changed then
      let restore := if strand = n+1 then 0 else n+1-strand
      have exchangeMarkov : MarkovEquivalent ⟨n+1,word⟩ ⟨n+1,expandWord changed⟩ :=
        same ▸ actual.property
      return ⟨rotateSteps restore changed,(rotateSteps_sound steps w).trans
        (exchangeMarkov.trans (rotateSteps_sound restore changed))⟩
    else none
  else none

end Jones.BraidDualBand
