import Proofs.ArtinWordReversing
import Proofs.BraidExchange

/-! Replay band-generator certificates by checking local Artin equalities. -/

namespace Jones.BandMarkovReplay

open SignedArtin WordReversing

structure Band where
  low : Nat
  high : Nat
  sign : Sign

abbrev Word := List Band

private def letters (n : Nat) (s : Sign) (indices : List Nat) : BraidWord n :=
  indices.filterMap fun i => if h : i < n then some ⟨⟨i,h⟩,s⟩ else none

private def realizeBand (n : Nat) (a : Band) : BraidWord n :=
  let indices := (List.range (a.high-a.low-1)).map fun i => a.low+i+1
  let frame := letters n .positive indices.reverse
  frame ++ letters n a.sign [a.low] ++ inverse frame

def realize (n : Nat) (w : Word) : BraidWord n := w.flatMap (realizeBand n)

private theorem realize_append (n : Nat) (u v : Word) :
    realize n (u ++ v) = realize n u ++ realize n v := List.flatMap_append

private def cycle (w : Word) (cut : Nat) : Word := w.drop cut ++ w.take cut

private theorem cycle_sound (n : Nat) (w : Word) (cut : Nat) :
    MarkovEquivalent ⟨n,realize n w⟩ ⟨n,realize n (cycle w cut)⟩ := by
  have source : realize n (w.take cut) ++ realize n (w.drop cut) = realize n w := by
    rw [← realize_append,List.take_append_drop]
  have target : realize n (cycle w cut) = realize n (w.drop cut) ++ realize n (w.take cut) :=
    List.flatMap_append
  rw [← source, target]
  exact .step (.cycle _ _)

private def shift (n : Nat) (a : Band) : Band :=
  let low := (a.low+1) % (n+1)
  let high := (a.high+1) % (n+1)
  ⟨min low high,max low high,a.sign⟩

private def delta (n : Nat) : BraidWord n := letters n .positive (List.range n).reverse

private def slideCheck (n : Nat) (a : Band) : Bool :=
  check 500 180 (realizeBand n a ++ delta n) (delta n ++ realizeBand n (shift n a))

private def bands (n : Nat) : List Band :=
  (List.range (n+1)).flatMap fun high =>
    (List.range high).flatMap fun low => [⟨low,high,.positive⟩,⟨low,high,.negative⟩]

private theorem slides_small :
    (List.range' 2 5).all (fun n => (bands n).all (slideCheck n)) = true := by
  decide +kernel

private def slideCheckCached (n : Nat) (a : Band) : Bool :=
  if 2 ≤ n ∧ n ≤ 6 ∧ a.low < a.high ∧ a.high ≤ n then true else slideCheck n a

private theorem slideCheckCached_sound (n : Nat) (a : Band)
    (accepted : slideCheckCached n a = true) : slideCheck n a = true := by
  unfold slideCheckCached at accepted
  split at accepted
  · rename_i bound
    obtain ⟨minimum,maximum,low,high⟩ := bound
    have width : n ∈ List.range' 2 5 := List.mem_range'.mpr ⟨n-2,by omega,by omega⟩
    have entry : a ∈ bands n := by
      apply List.mem_flatMap.mpr
      refine ⟨a.high,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨a.low,List.mem_range.mpr low,?_⟩
      cases a with
      | mk low high sign => cases sign <;> simp
    exact List.all_eq_true.mp (List.all_eq_true.mp slides_small n width) a entry
  · exact accepted

private theorem slide_sound (n : Nat) (w : Word) (checked : w.all (slideCheck n) = true) :
    Equivalent (realize n w ++ delta n) (delta n ++ realize n (w.map (shift n))) := by
  induction w with
  | nil => simp only [realize,List.map_nil,List.flatMap_nil,List.nil_append,List.append_nil]; exact .refl _
  | cons a rest ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp checked
    have tailMove := (ih last).context (realizeBand n a) []
    have headMove := (check_sound _ _ _ _ first).context [] (realize n (rest.map (shift n)))
    simpa only [realize,List.flatMap_cons,List.map_cons,List.nil_append,List.append_nil,List.append_assoc]
      using tailMove.trans (by simpa only [realize,List.flatMap_cons,List.nil_append,
        List.append_nil,List.append_assoc] using headMove)

private abbrev AtWidth (n : Nat) (w : Word) :=
  {v : Word // MarkovEquivalent ⟨n,realize n w⟩ ⟨n,realize n v⟩}

private def shiftOnce (n : Nat) (w : Word) : Option (AtWidth n w) :=
  if checked : w.all (slideCheckCached n) = true then
    some ⟨w.map (shift n),by
      have valid : w.all (slideCheck n) = true := List.all_eq_true.mpr (fun a listed =>
        slideCheckCached_sound n a (List.all_eq_true.mp checked a listed))
      have insert := ((append_inverse_cancel (delta n)).context (realize n w) []).symm
      have slide := (slide_sound n w valid).context [] (inverse (delta n))
      have move : Equivalent (realize n w)
          (delta n ++ realize n (w.map (shift n)) ++ inverse (delta n)) := by
        simpa only [List.append_assoc,List.append_nil,List.nil_append] using insert.trans
          (by simpa only [List.append_assoc,List.append_nil,List.nil_append] using slide)
      exact move.markov.trans (conjugate_markov _ _)⟩
  else none

private def shiftWord (n : Nat) : Nat → (w : Word) → Option (AtWidth n w)
  | 0, w => some ⟨w,.refl _⟩
  | k+1, w => do
    let first ← shiftOnce n w
    let last ← shiftWord n k first.val
    return ⟨last.val,first.property.trans last.property⟩

private def replacePrefix (n : Nat) (w : Word) (cut count : Nat) (replacement : Word) :
    Option (AtWidth n w) :=
  let rotated := cycle w cut
  let rest := rotated.drop count
  if checked : check 500 180 (realize n (rotated.take count)) (realize n replacement) = true then
    some ⟨replacement ++ rest,by
      have source : realize n (rotated.take count) ++ realize n rest = realize n rotated := by
        rw [← realize_append,List.take_append_drop]
      have rewrite := (check_sound _ _ _ _ checked).context [] (realize n rest)
      exact (cycle_sound n w cut).trans (by
        simpa only [realize_append,source,List.nil_append] using rewrite.markov)⟩
  else none

private def containsVertex (v : Nat) (a : Band) : Bool := a.low == v || a.high == v

private def outerFrame (n endpoint : Nat) : BraidWord n :=
  if endpoint = n then [] else realizeBand n ⟨endpoint,n,.positive⟩

private def artinCheck (source target : BraidWord n) : Bool :=
  checkScan 8000 source target || checkScan 8000 target source

private theorem artinCheck_sound {source target : BraidWord n}
    (checked : artinCheck source target = true) : Equivalent source target := by
  rcases Bool.or_eq_true_iff.mp checked with forward | backward
  · exact checkScan_sound _ _ _ forward
  · exact (checkScan_sound _ _ _ backward).symm

private def flypeLast (n : Nat) (w : Word) (twists second : Nat)
    (keepEndpoints : Bool) : Option (AtWidth (n+1) w) := do
  let block := w.take twists
  let a ← block.head?
  let b ← w[second]?
  let middle := (w.drop twists).take (second-twists)
  let back := w.drop (second+1)
  let u := outerFrame n a.low
  let v := outerFrame n b.low
  let x := realize n middle
  let y := realize n back
  let signs := block.map Band.sign
  let before := BraidExchange.conjugatedOuterPower u signs ++ x.map Crossing.widen ++
    BraidExchange.conjugatedOuterPower v [b.sign] ++ y.map Crossing.widen
  let after := BraidExchange.conjugatedOuterPower u [b.sign] ++ x.map Crossing.widen ++
    BraidExchange.conjugatedOuterPower v signs ++ y.map Crossing.widen
  let changed := if keepEndpoints then
    {a with sign := b.sign} :: middle ++ block.map (fun c => {b with sign := c.sign}) ++ back
    else b :: middle ++ block ++ back
  if entry : artinCheck (realize (n+1) w) before = true then
    if exit : artinCheck after (realize (n+1) changed) = true then
      some ⟨changed,(artinCheck_sound entry).markov.trans
        ((BraidExchange.flype_conjugated u v x y b.sign signs).trans (artinCheck_sound exit).markov)⟩
    else none
  else none

private def trimLast (n : Nat) (w : Word) :
    Option {v : Word // MarkovEquivalent ⟨n+1,realize (n+1) w⟩ ⟨n,realize n v⟩} := do
  let cut ← w.findIdx? (containsVertex (n+1))
  match form : cycle w cut with
  | [] => none
  | a :: rest =>
    let undo := outerFrame n a.low
    let lower := realize n rest
    let c : Crossing (n+1) := ⟨Fin.last n,a.sign⟩
    let u := undo.map Crossing.widen
    let tail := lower.map Crossing.widen
    if indices : realize (n+1) rest = tail then
      if checked : check 500 180 (realizeBand (n+1) a) (inverse u ++ [c] ++ u) = true then
        some ⟨rest,by
          have patch := (check_sound _ _ _ _ checked).context [] tail
          have begin : Equivalent (realize (n+1) (cycle w cut)) (inverse u ++ [c] ++ u ++ tail) := by
            rw [form]
            change Equivalent (realizeBand (n+1) a ++ realize (n+1) rest) _
            simpa only [List.nil_append,indices] using patch
          have cycleUndo : MarkovEquivalent ⟨n+1,inverse u ++ [c] ++ u ++ tail⟩
              ⟨n+1,[c] ++ (u ++ tail ++ inverse u)⟩ := by
            simpa only [List.append_assoc] using MarkovEquivalent.step (.cycle (inverse u) ([c] ++ u ++ tail))
          have cycleCrossing := MarkovEquivalent.step (.cycle [c] (u ++ tail ++ inverse u))
          have trim : MarkovEquivalent ⟨n+1,u ++ tail ++ inverse u ++ [c]⟩ ⟨n,undo ++ lower ++ inverse undo⟩ := by
            simpa only [u,tail,c,List.map_append,inverse_map_widen] using
              (MarkovEquivalent.step (MarkovStep.stabilize (undo ++ lower ++ inverse undo) a.sign)).symm
          exact (cycle_sound (n+1) w cut).trans (begin.markov.trans
            (cycleUndo.trans (cycleCrossing.trans (trim.trans (conjugate_markov lower undo)))))⟩
      else none
    else none

private def stabilize (n : Nat) (w : Word) (cut : Nat) (sign : Sign) :
    Option {v : Word // MarkovEquivalent ⟨n,realize n w⟩ ⟨n+1,realize (n+1) v⟩} :=
  let rotated := cycle w cut
  let outer : Band := ⟨n,n+1,sign⟩
  if wide : realize (n+1) rotated = (realize n rotated).map Crossing.widen then
    some ⟨outer :: rotated,by
      have outer_eq : realizeBand (n+1) outer = [⟨Fin.last n,sign⟩] := by
        simp [realizeBand,outer,letters,Fin.last,inverse]
      have endpoint : realize (n+1) (outer :: rotated) =
          [⟨Fin.last n,sign⟩] ++ (realize n rotated).map Crossing.widen := by
        change realizeBand (n+1) outer ++ realize (n+1) rotated = _
        rw [outer_eq,wide]
      rw [endpoint]
      exact (cycle_sound n w cut).trans
        ((MarkovEquivalent.step (.stabilize (realize n rotated) sign)).trans
          (MarkovEquivalent.step (.cycle ((realize n rotated).map Crossing.widen) [⟨Fin.last n,sign⟩])))⟩
  else none

inductive Edit where
  | rewrite (cut : Nat) (replacement : Word)
  | turn (steps cut : Nat)
  | trim (vertex : Nat)
  | stabilize (cut : Nat) (sign : Sign)
  | insert (cut : Nat) (band : Band)
  | flype (cut twists second vertex : Nat)
  /-- Apply a conjugated flype with the frames of the two outer bands fixed. -/
  | flypeMixed (cut twists second vertex : Nat)

private structure Reached (n : Nat) (word : Word) where
  gaps : Nat
  target : Word
  sound : MarkovEquivalent ⟨n,realize n word⟩ ⟨gaps,realize gaps target⟩

private def flypeAtVertex (n : Nat) (w : Word) (cut twists second vertex : Nat)
    (keepEndpoints : Bool) : Option (Reached n w) :=
  match n with
  | 0 => none
  | k+1 => do
    let rotated := cycle w cut
    let shifted ← shiftWord (k+1) (k+1-vertex) rotated
    let moved ← flypeLast k shifted.val twists second keepEndpoints
    let result ← shiftWord (k+1) ((vertex+1) % (k+2)) moved.val
    return ⟨k+1,result.val,(cycle_sound (k+1) w cut).trans
      (shifted.property.trans (moved.property.trans result.property))⟩

private def perform (n : Nat) (w : Word) : Edit → Option (Reached n w)
  | .rewrite cut replacement =>
    (replacePrefix n w cut 2 replacement).map fun v => ⟨n,v.val,v.property⟩
  | .turn steps cut => do
    let v ← shiftWord n (steps % (n+1)) (cycle w cut)
    return ⟨n,v.val,(cycle_sound n w cut).trans v.property⟩
  | .stabilize cut sign =>
    (stabilize n w cut sign).map fun v => ⟨n+1,v.val,v.property⟩
  | .trim vertex =>
    match n with
    | 0 => none
    | k+1 => do
      let shifted ← shiftWord (k+1) (k+1-vertex) w
      let small ← trimLast k shifted.val
      let result ← shiftWord k (vertex % (k+1)) small.val
      return ⟨k,result.val,shifted.property.trans (small.property.trans result.property)⟩
  | .insert cut band =>
    let inverseBand := {band with sign := band.sign.flip}
    (replacePrefix n w cut 0 [band,inverseBand]).map fun v => ⟨n,v.val,v.property⟩
  | .flype cut twists second vertex =>
    flypeAtVertex n w cut twists second vertex false
  | .flypeMixed cut twists second vertex =>
    flypeAtVertex n w cut twists second vertex true

private def replay (n : Nat) (w : Word) : List Edit → Option (Reached n w)
  | [] => some ⟨n,w,.refl _⟩
  | edit :: edits => do
    let first ← perform n w edit
    let last ← replay first.gaps first.target edits
    return ⟨last.gaps,last.target,first.sound.trans last.sound⟩

/-- Check a band replay without expanding every local relation into an Artin path. -/
def checkTo (n : Nat) (w : Word) (goal : Braid → Bool) (edits : List Edit) : Bool :=
  (replay n w edits).any fun result => goal ⟨result.gaps,realize result.gaps result.target⟩

theorem checkTo_sound {n : Nat} {w : Word} {goal : Braid → Bool} {edits : List Edit}
    (accepted : checkTo n w goal edits = true) :
    ∃ target, MarkovEquivalent ⟨n,realize n w⟩ target ∧ goal target = true := by
  cases h : replay n w edits with
  | none => simp [checkTo,h] at accepted
  | some result =>
    exact ⟨⟨result.gaps,realize result.gaps result.target⟩,result.sound,by simpa [checkTo,h] using accepted⟩

/-- Check an Artin conjugation to the initial band word and then its band replay. -/
def checkFrom (source conjugator : BraidWord n) (seed : Word)
    (goal : Braid → Bool) (edits : List Edit) : Bool :=
  let word := conjugator ++ source ++ inverse conjugator
  let prepared := realize n seed
  (checkScan 8000 word prepared || checkScan 8000 prepared word) && checkTo n seed goal edits

theorem checkFrom_sound {source conjugator : BraidWord n} {seed : Word}
    {goal : Braid → Bool} {edits : List Edit} (accepted : checkFrom source conjugator seed goal edits = true) :
    ∃ target, MarkovEquivalent ⟨n,source⟩ target ∧ goal target = true := by
  obtain ⟨bridge,replayed⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨target,move,reached⟩ := checkTo_sound replayed
  have equivalent := artinCheck_sound bridge
  exact ⟨target,(conjugate_markov source conjugator).symm.trans (equivalent.markov.trans move),reached⟩

end Jones.BandMarkovReplay
