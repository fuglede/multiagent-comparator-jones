import Proofs.BraidDualBand

/-! Replay in band generators, with soundness in the Artin and Markov model. -/

namespace Jones.BraidDualBand

open SignedArtin

local infix:50 " ≈ₐ " => Equivalent

/-- A signed band with endpoints `low` and `low+length+1`. -/
structure Factor (n : Nat) where
  low : Nat
  length : Nat
  fits : low+length < n
  sign : Sign
  deriving DecidableEq

def Factor.high (a : Factor n) : Nat := a.low+a.length+1

def Factor.inv (a : Factor n) : Factor n := {a with sign := a.sign.flip}

def Factor.toWord (a : Factor n) : BraidWord n := band a.low a.length a.fits a.sign

def Factor.fromCrossing (c : Crossing n) : Factor n := ⟨c.index.val,0,c.index.isLt,c.sign⟩

def expandWord (w : List (Factor n)) : BraidWord n := w.flatMap Factor.toWord

@[simp] theorem expandWord_append (u v : List (Factor n)) :
    expandWord (u ++ v) = expandWord u ++ expandWord v := List.flatMap_append

@[simp] theorem expandWord_fromCrossings (w : BraidWord n) :
    expandWord (w.map Factor.fromCrossing) = w := by
  induction w with
  | nil => rfl
  | cons c tail ih =>
    obtain ⟨i,s⟩ := c
    change (⟨⟨i.val,_⟩,s⟩ : Crossing n) :: expandWord (tail.map Factor.fromCrossing) = _
    rw [ih]

private theorem inverse_toWord (a : Factor n) : inverse a.toWord = a.inv.toWord :=
  inverse_band a.low a.length a.fits a.sign

private def separate (a b : Factor n) : Bool :=
  a.high < b.low || b.high < a.low ||
    (a.low < b.low && b.high < a.high) || (b.low < a.low && a.high < b.high)

private theorem commute_of_separate (a b : Factor n) (ok : separate a b = true) :
    a.toWord ++ b.toWord ≈ₐ b.toWord ++ a.toWord := by
  simp only [separate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ((below | above) | inside) | contains
  · exact commute_separated a.low a.length b.low b.length a.fits b.fits a.sign b.sign below
  · exact (commute_separated b.low b.length a.low a.length b.fits a.fits b.sign a.sign above).symm
  · exact commute_enclosed a.low a.length a.fits a.sign b.toWord (fun c hc => by
      have h := band_bounds b.low b.length b.fits b.sign hc
      dsimp [Factor.high] at inside
      omega)
  · exact (commute_enclosed b.low b.length b.fits b.sign a.toWord (fun c hc => by
      have h := band_bounds a.low a.length a.fits a.sign hc
      dsimp [Factor.high] at contains
      omega)).symm

private theorem commute_prefix (a : Factor n) (w : List (Factor n))
    (ok : ∀ b ∈ w, separate a b = true) :
    a.toWord ++ expandWord w ≈ₐ expandWord w ++ a.toWord := by
  induction w with
  | nil =>
    change a.toWord ++ [] ≈ₐ [] ++ a.toWord
    simpa only [List.append_nil,List.nil_append] using Equivalent.refl a.toWord
  | cons b tail ih =>
    change a.toWord ++ (b.toWord ++ expandWord tail) ≈ₐ (b.toWord ++ expandWord tail) ++ a.toWord
    have move := (commute_of_separate a b (ok b List.mem_cons_self)).context [] (expandWord tail)
    have rest := (ih fun c hc => ok c (List.mem_cons_of_mem _ hc)).context b.toWord []
    calc
      _ ≈ₐ b.toWord ++ (a.toWord ++ expandWord tail) := by
        simpa only [List.append_assoc,List.nil_append] using move
      _ ≈ₐ _ := by simpa only [List.append_assoc,List.append_nil] using rest

private structure Rule (n : Nat) where
  before : Factor n × Factor n
  after : Factor n × Factor n
  sound : before.1.toWord ++ before.2.toWord ≈ₐ after.1.toWord ++ after.2.toWord

private def Rule.symm (r : Rule n) : Rule n := ⟨r.after,r.before,r.sound.symm⟩

private def Rule.invert (r : Rule n) : Rule n :=
  ⟨(r.before.2.inv,r.before.1.inv),(r.after.2.inv,r.after.1.inv),by
    simpa only [inverse_append,inverse_toWord] using r.sound.invert⟩

private def Rule.mixed (r : Rule n) : Rule n := by
  let a := r.before.1.toWord
  let b := r.before.2.toWord
  let c := r.after.1.toWord
  let d := r.after.2.toWord
  refine ⟨(r.before.1.inv,r.after.1),(r.before.2,r.after.2.inv),?_⟩
  rw [← inverse_toWord, ← inverse_toWord]
  change inverse a ++ c ≈ₐ b ++ inverse d
  calc
    _ ≈ₐ inverse a ++ (c ++ d) ++ inverse d := by
      simpa only [List.append_assoc,List.nil_append,List.append_nil] using
        (append_inverse_cancel d).symm.context (inverse a ++ c) []
    _ ≈ₐ inverse a ++ (a ++ b) ++ inverse d := r.sound.symm.context (inverse a) (inverse d)
    _ ≈ₐ _ := by
      simpa only [List.append_assoc,List.nil_append] using (inverse_append_cancel a).context [] (b ++ inverse d)

private def triangleRules (a b : Factor n) : List (Rule n) :=
  let lo := min a.low b.low
  let mid := if a.low = b.low then min a.high b.high else max a.low b.low
  let hi := max a.high b.high
  if ends : lo < mid ∧ mid < hi ∧ hi ≤ n then
    let l := mid-lo-1
    let r := hi-mid-1
    have fits : lo+l+1+r < n := by dsimp [l,r]; omega
    let lower : Factor n := ⟨lo,l,by omega,.positive⟩
    let upper : Factor n := ⟨lo+l+1,r,fits,.positive⟩
    let across : Factor n := ⟨lo,l+1+r,by omega,.positive⟩
    let ra : Rule n := ⟨(upper,lower),(lower,across),slide_upper lo l r fits⟩
    let rb : Rule n := ⟨(upper,lower),(across,upper),slide_lower lo l r fits⟩
    let rc : Rule n := ⟨ra.after,rb.after,ra.sound.symm.trans rb.sound⟩
    [ra,rb,rc].flatMap fun step =>
      [step,step.symm,step.invert,step.invert.symm,step.mixed,step.mixed.symm,
        step.symm.mixed,step.symm.mixed.symm]
  else []

private def triangle (a b x y : Factor n) : Option (PLift (a.toWord ++ b.toWord ≈ₐ x.toWord ++ y.toWord)) := do
  let r ← (triangleRules a b).find? fun r => decide (r.before = (a,b) ∧ r.after = (x,y))
  if bf : r.before = (a,b) then
    if af : r.after = (x,y) then
      some ⟨by simpa only [bf,af] using r.sound⟩
    else none
  else none

private structure Exposure (w : List (Factor n)) where
  first : Factor n
  rest : List (Factor n)
  sound : expandWord w ≈ₐ first.toWord ++ expandWord rest

private def expose (pos : Nat) (w : List (Factor n)) : Option (Exposure w) :=
  match pos,w with
  | _,[] => none
  | 0,a::tail => some ⟨a,tail,.refl _⟩
  | j+1,a::tail => do
    let e ← expose j tail
    if h : separate a e.first = true then
      have first := e.sound.context a.toWord []
      have pass := (commute_of_separate a e.first h).context [] (expandWord e.rest)
      return ⟨e.first,a::e.rest,by
        change a.toWord ++ expandWord tail ≈ₐ e.first.toWord ++ (a.toWord ++ expandWord e.rest)
        have first' : a.toWord ++ expandWord tail ≈ₐ a.toWord ++ (e.first.toWord ++ expandWord e.rest) := by
          simpa only [List.append_nil] using first
        exact first'.trans (by simpa only [List.nil_append,List.append_assoc] using pass)⟩
    else none

private def rotate (w : List α) (cut : Nat) : List α := w.drop cut ++ w.take cut

/-- Move positions after the initial cyclic cut are relative to the list
with the earlier exposed factors removed. -/
inductive Edit (n : Nat) where
  | cancel (cut second : Nat)
  | triangle (cut second : Nat) (first next : Factor n)
  | shrink (cut second third : Nat) (replacement : Factor n)
  | commuteCycle (cut count : Nat)

private theorem rotate_sound (w : List (Factor n)) (cut : Nat) :
    MarkovEquivalent ⟨n,expandWord w⟩ ⟨n,expandWord (rotate w cut)⟩ := by
  have step := MarkovStep.cycle (expandWord (w.take cut)) (expandWord (w.drop cut))
  rw [← expandWord_append, List.take_append_drop, ← expandWord_append] at step
  exact .step step

private structure Reached (w : List (Factor n)) where
  target : List (Factor n)
  sound : MarkovEquivalent ⟨n,expandWord w⟩ ⟨n,expandWord target⟩

private def applyCore (w : List (Factor n)) : Edit n → Option (Reached w)
  | .commuteCycle cut count =>
    match rotated : rotate w cut with
    | [] => none
    | a :: tail =>
      let front := tail.take count
      let back := tail.drop count
      if checked : front.all (separate a) = true then
        have slide := commute_prefix a front (List.all_eq_true.mp checked)
        have split : tail = front ++ back := (List.take_append_drop count tail).symm
        have rearrange : expandWord (a::tail) ≈ₐ expandWord (front ++ a::back) := by
          rw [split,expandWord_append]
          change a.toWord ++ expandWord (front ++ back) ≈ₐ expandWord front ++ (a.toWord ++ expandWord back)
          rw [expandWord_append]
          simpa only [List.append_assoc,List.nil_append] using slide.context [] (expandWord back)
        have cycle := MarkovEquivalent.step (.cycle (expandWord front) (expandWord (a::back)))
        have move : MarkovEquivalent ⟨n,expandWord (front ++ a::back)⟩ ⟨n,expandWord ((a::back) ++ front)⟩ := by
          simpa only [expandWord_append] using cycle
        some ⟨(a::back) ++ front,(rotate_sound w cut).trans
          (rotated.symm ▸ (rearrange.markov.trans move))⟩
      else none
  | .cancel cut j => do
    let e ← expose 0 (rotate w cut)
    let f ← expose j e.rest
    if h : f.first = e.first.inv then
      let a := e.first.toWord
      let tail := expandWord f.rest
      have first := e.sound.trans (by
        simpa only [List.append_nil] using f.sound.context a [])
      have cancel : a ++ (f.first.toWord ++ tail) ≈ₐ tail := by
        rw [h, ← inverse_toWord]
        simpa only [List.nil_append,List.append_assoc] using (append_inverse_cancel a).context [] tail
      return ⟨f.rest,(rotate_sound w cut).trans (first.trans cancel).markov⟩
    else none
  | .triangle cut j x y => do
    let e ← expose 0 (rotate w cut)
    let f ← expose j e.rest
    let move ← triangle e.first f.first x y
    let first := e.sound.trans (by simpa only [List.append_nil] using f.sound.context e.first.toWord [])
    have last : e.first.toWord ++ (f.first.toWord ++ expandWord f.rest) ≈ₐ expandWord (x::y::f.rest) := by
      simpa only [expandWord,List.flatMap_cons,List.nil_append,List.append_assoc] using
        move.down.context [] (expandWord f.rest)
    return ⟨x::y::f.rest,(rotate_sound w cut).trans (first.trans last).markov⟩
  | .shrink cut j k replacement => do
    let e ← expose 0 (rotate w cut)
    let f ← expose j e.rest
    let g ← expose k f.rest
    if h : g.first = e.first.inv then
      let a := e.first.toWord
      let b := f.first.toWord
      let tail := expandWord g.rest
      let first := e.sound.trans (by simpa only [List.append_nil] using f.sound.context a [])
      have third : a ++ (b ++ expandWord f.rest) ≈ₐ a ++ b ++ (g.first.toWord ++ tail) := by
        simpa only [List.append_nil,List.append_assoc] using g.sound.context (a ++ b) []
      let move ← triangle e.first f.first replacement e.first
      have mid : a ++ b ++ (g.first.toWord ++ tail) ≈ₐ replacement.toWord ++ a ++ (inverse a ++ tail) := by
        rw [h, ← inverse_toWord]
        simpa only [List.nil_append] using move.down.context [] (inverse a ++ tail)
      have last : replacement.toWord ++ a ++ (inverse a ++ tail) ≈ₐ expandWord (replacement::g.rest) := by
        change replacement.toWord ++ a ++ (inverse a ++ tail) ≈ₐ replacement.toWord ++ tail
        simpa only [List.append_assoc,List.nil_append] using
          (append_inverse_cancel a).context replacement.toWord tail
      return ⟨replacement::g.rest,(rotate_sound w cut).trans (first.trans (third.trans (mid.trans last))).markov⟩
    else none

private def replay (source : List (Factor n)) : List (Edit n) → Option (Reached source)
  | [] => some ⟨source,.refl _⟩
  | edit :: edits => do
    let first ← applyCore source edit
    let next ← replay first.target edits
    return ⟨next.target,first.sound.trans next.sound⟩

/-- Continue a checked replay from a list of band factors. -/
def replayFrom (source : List (Factor n)) (edits : List (Edit n)) :
    Option {target : List (Factor n) // MarkovEquivalent ⟨n,expandWord source⟩ ⟨n,expandWord target⟩} :=
  (replay source edits).map fun r => ⟨r.target,r.sound⟩

/-- Compute the result of a band replay starting from ordinary crossings. -/
def result (w : BraidWord n) (edits : List (Edit n)) : Option (List (Factor n)) :=
  (replay (w.map Factor.fromCrossing) edits).map Reached.target

theorem result_sound {w : BraidWord n} {edits : List (Edit n)} {target : List (Factor n)}
    (reached : result w edits = some target) : MarkovEquivalent ⟨n,w⟩ ⟨n,expandWord target⟩ := by
  cases found : replay (w.map Factor.fromCrossing) edits with
  | none => simp [result,found] at reached
  | some r =>
    have eq : r.target = target := by simpa [result,found] using reached
    simpa only [expandWord_fromCrossings,eq] using r.sound

/-- Check an exact list of band factors against a replay starting from an
ordinary signed word. -/
def check (w : BraidWord n) (edits : List (Edit n)) (target : List (Factor n)) : Bool :=
  decide (result w edits = some target)

theorem check_sound {w : BraidWord n} {edits : List (Edit n)} {target : List (Factor n)}
    (accepted : check w edits target = true) : MarkovEquivalent ⟨n,w⟩ ⟨n,expandWord target⟩ :=
  result_sound (of_decide_eq_true accepted)

end Jones.BraidDualBand
