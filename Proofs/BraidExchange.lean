import Proofs.SignedArtinMoves

/-!
Right flypes and exchange moves follow from Artin and Markov steps.
The flype sequence follows Lipshitz, Ng and Sarkar, *On transverse
invariants from Khovanov homology*, equation (2.1).
-/

namespace Jones.BraidExchange

open SignedArtin

local infix:50 " ≈ₐ " => Equivalent
local infix:50 " ≈ₘ " => MarkovEquivalent
local instance : Trans MarkovEquivalent MarkovEquivalent MarkovEquivalent :=
  ⟨MarkovEquivalent.trans⟩

private def letter (i : Fin n) (s : Sign) : Crossing n := ⟨i,s⟩

private def power (i : Fin n) (signs : List Sign) : BraidWord n := signs.map (letter i)

private theorem letter_widen (i : Fin n) (s : Sign) :
    (letter i s).widen = letter i.castSucc s := rfl

private theorem power_widen (i : Fin n) (signs : List Sign) :
    (power i signs).map Crossing.widen = power i.castSucc signs := by
  induction signs with
  | nil => rfl
  | cons s signs ih => exact congrArg (letter i.castSucc s :: ·) ih

private theorem power_append (i : Fin n) (left right : List Sign) :
    power i (left ++ right) = power i left ++ power i right :=
  List.map_append

private theorem commute_crossing (c : Crossing n) (w : BraidWord n)
    (commute : ∀ d ∈ w, [c,d] ≈ₐ [d,c]) : [c] ++ w ≈ₐ w ++ [c] := by
  induction w with
  | nil => exact .refl _
  | cons d tail ih =>
    calc
      _ ≈ₐ d :: c :: tail := by
        simpa only [List.nil_append, List.cons_append] using
          (commute d List.mem_cons_self).context [] tail
      _ ≈ₐ _ := by
        simpa only [List.append_nil, List.nil_append, List.cons_append] using
          (ih fun e he => commute e (List.mem_cons_of_mem _ he)).context [d] []

private theorem commute_blocks (u v : BraidWord n)
    (commute : ∀ c ∈ u, ∀ d ∈ v, [c,d] ≈ₐ [d,c]) : u ++ v ≈ₐ v ++ u := by
  induction u with
  | nil => simpa only [List.nil_append, List.append_nil] using Equivalent.refl v
  | cons c tail ih =>
    calc
      _ ≈ₐ [c] ++ (v ++ tail) := by
        simpa only [List.append_nil, List.nil_append, List.cons_append] using
          (ih fun d hd => commute d (List.mem_cons_of_mem _ hd)).context [c] []
      _ ≈ₐ _ := by
        simpa only [List.append_assoc, List.nil_append, List.cons_append] using
          (commute_crossing c v (commute c List.mem_cons_self)).context [] tail

private theorem commute_last (w : BraidWord (n+1)) (signs : List Sign)
    (bound : ∀ c ∈ w, c.index.val < n) :
    power (Fin.last (n+1)) signs ++ w.map Crossing.widen ≈ₐ
    w.map Crossing.widen ++ power (Fin.last (n+1)) signs := by
  apply commute_blocks
  intro c hc d hd
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hd
  have below := bound old hold
  cases old with
  | mk index sign =>
    change index.val < n at below
    exact commute_signed (Fin.last (n+1)) index.castSucc s sign
      (.inr (by simpa only [Fin.val_castSucc, Fin.val_last] using Nat.succ_lt_succ below))

private theorem cancel_letters (i : Fin n) (s : Sign) :
    [letter i s,letter i s.flip] ≈ₐ [] := .step (.cancel i s)

private theorem commute_same (i : Fin n) (s t : Sign) :
    [letter i s,letter i t] ≈ₐ [letter i t,letter i s] := by
  cases s <;> cases t
  · exact .refl _
  · exact (cancel_letters i .positive).trans (cancel_letters i .negative).symm
  · exact (cancel_letters i .negative).trans (cancel_letters i .positive).symm
  · exact .refl _

private theorem slide_power (i j : Fin n) (s : Sign) (signs : List Sign)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    [letter i s,letter j s] ++ power i signs ≈ₐ power j signs ++ [letter i s,letter j s] := by
  induction signs with
  | nil => exact .refl _
  | cons t signs ih =>
    calc
      _ ≈ₐ letter j t :: ([letter i s,letter j s] ++ power i signs) := by
        exact (braid_signed_right i j s t adjacent).context [] (power i signs)
      _ ≈ₐ _ := by
        simpa only [power, List.map_cons, List.nil_append, List.cons_append, List.append_nil] using
          ih.context [letter j t] []

private theorem insert_cancel_at_power (i : Fin n) (s : Sign) (signs : List Sign) :
    [letter i s] ++ power i (signs ++ [s.flip]) ≈ₐ power i signs := by
  have cross := commute_crossing (letter i s) (power i signs) (by
    intro c hc
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
    exact commute_same i s t)
  calc
    _ ≈ₐ power i signs ++ [letter i s,letter i s.flip] := by
      simpa only [power_append, show power i [s.flip] = [letter i s.flip] from rfl,
        List.append_assoc, List.cons_append, List.nil_append] using cross.context [] [letter i s.flip]
    _ ≈ₐ _ := by
      simpa only [List.append_nil] using
        (cancel_letters i s).context (power i signs) []

/-- Move a power of the outer generator past one outer crossing by a flype.
The two intervening blocks stay in the smaller braid group. -/
theorem flype (a b : BraidWord (n+1)) (s : Sign) (signs : List Sign)
    (aBound : ∀ c ∈ a, c.index.val < n) (bBound : ∀ c ∈ b, c.index.val < n) :
    ⟨n+1,a ++ power (Fin.last n) signs ++ b ++ [letter (Fin.last n) s]⟩ ≈ₘ
    ⟨n+1,a ++ [letter (Fin.last n) s] ++ b ++ power (Fin.last n) signs⟩ := by
  let i := Fin.last n
  let j := i.castSucc
  let k := Fin.last (n+1)
  let x := letter i s
  let y := letter j s
  let z := letter k s
  let A := a.map Crossing.widen
  let B := b.map Crossing.widen
  let extended := signs ++ [s.flip]
  let P := power i signs
  let Q := power i extended
  let X := power j extended
  let Y := power k extended
  let before := Q ++ b ++ [x] ++ a ++ [x]
  let after := [x] ++ a ++ [x] ++ b ++ Q
  have adjacent : j.val + 1 = k.val := rfl
  have liftQ : Q.map Crossing.widen = X := power_widen i extended
  have liftX : x.widen = y := rfl
  have yzB : [z] ++ B ≈ₐ B ++ [z] := commute_last b [s] bBound
  have YA : Y ++ A ≈ₐ A ++ Y := commute_last a extended aBound
  calc
    ⟨n+1,a ++ P ++ b ++ [x]⟩ ≈ₘ ⟨n+1,a ++ [x] ++ Q ++ b ++ [x]⟩ := by
      simpa only [List.append_assoc] using
        ((insert_cancel_at_power i s signs).symm.context a (b ++ [x])).markov
    _ ≈ₘ ⟨n+1,before⟩ := by
      simpa only [before, List.append_assoc] using
        (MarkovEquivalent.step (.cycle (a ++ [x]) (Q ++ b ++ [x])))
    _ ≈ₘ ⟨n+2,before.map Crossing.widen ++ [z]⟩ :=
      .step (.stabilize before s)
    _ ≈ₘ ⟨n+2,A ++ [y,z] ++ X ++ B ++ [y]⟩ := by
      simp only [before, List.map_append, List.map_cons, List.map_nil, liftX, liftQ]
      simpa only [A, B, List.append_assoc, List.cons_append, List.nil_append] using
        (MarkovEquivalent.step (.cycle (X ++ B ++ [y]) (A ++ [y,z])))
    _ ≈ₘ ⟨n+2,A ++ Y ++ [y,z] ++ B ++ [y]⟩ := by
      simpa only [List.append_assoc] using
        ((slide_power j k s extended (.inl adjacent)).context A (B ++ [y])).markov
    _ ≈ₘ ⟨n+2,A ++ Y ++ [y] ++ B ++ [z,y]⟩ := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (yzB.context (A ++ Y ++ [y]) [y]).markov
    _ ≈ₘ ⟨n+2,Y ++ A ++ [y] ++ B ++ [z,y]⟩ := by
      simpa only [List.nil_append, List.append_assoc] using
        (YA.symm.context [] ([y] ++ B ++ [z,y])).markov
    _ ≈ₘ ⟨n+2,A ++ [y] ++ B ++ [z,y] ++ Y⟩ := by
      simpa only [List.append_assoc] using
        (MarkovEquivalent.step (.cycle Y (A ++ [y] ++ B ++ [z,y])))
    _ ≈ₘ ⟨n+2,A ++ [y] ++ B ++ X ++ [z,y]⟩ := by
      simpa only [List.append_assoc, List.append_nil] using
        ((slide_power k j s extended (.inr adjacent)).context (A ++ [y] ++ B) []).markov
    _ ≈ₘ ⟨n+2,after.map Crossing.widen ++ [z]⟩ := by
      simp only [after, List.map_append, List.map_cons, List.map_nil, liftX, liftQ]
      simpa only [A, B, List.append_assoc, List.cons_append, List.nil_append] using
        (MarkovEquivalent.step (.cycle (A ++ [y] ++ B ++ X ++ [z]) [y]))
    _ ≈ₘ ⟨n+1,after⟩ := (MarkovEquivalent.step (.stabilize after s)).symm
    _ ≈ₘ ⟨n+1,a ++ [x] ++ b ++ Q ++ [x]⟩ := by
      simpa only [after, List.append_assoc] using
        (MarkovEquivalent.step (.cycle [x] (a ++ [x] ++ b ++ Q)))
    _ ≈ₘ ⟨n+1,a ++ [x] ++ b ++ P⟩ := by
      have cancel : [letter i s.flip,x] ≈ₐ [] := by cases s <;> exact .step (.cancel i _)
      have qForm : Q = P ++ [letter i s.flip] := power_append i signs [s.flip]
      simpa only [qForm, List.append_assoc, List.append_nil, List.cons_append, List.nil_append] using
        (cancel.context (a ++ [x] ++ b ++ P) []).markov

/-- Exchange a pair of opposite rightmost crossings separated by words
using only the smaller braid group. -/
theorem exchange (a b : BraidWord (n+1)) (s : Sign)
    (aBound : ∀ c ∈ a, c.index.val < n) (bBound : ∀ c ∈ b, c.index.val < n) :
    ⟨n+1,[⟨Fin.last n,s⟩] ++ a ++ [⟨Fin.last n,s.flip⟩] ++ b⟩ ≈ₘ
    ⟨n+1,[⟨Fin.last n,s.flip⟩] ++ a ++ [⟨Fin.last n,s⟩] ++ b⟩ := by
  let x := letter (Fin.last n) s
  let y := letter (Fin.last n) s.flip
  calc
    ⟨n+1,[x] ++ a ++ [y] ++ b⟩ ≈ₘ ⟨n+1,b ++ [x] ++ a ++ [y]⟩ := by
      simpa only [List.append_assoc] using
        (MarkovEquivalent.step (.cycle ([x] ++ a ++ [y]) b))
    _ ≈ₘ ⟨n+1,b ++ [y] ++ a ++ [x]⟩ := by
      cases s <;> exact flype b a _ [_] bBound aBound
    _ ≈ₘ ⟨n+1,[y] ++ a ++ [x] ++ b⟩ := by
      simpa only [List.append_assoc] using
        (MarkovEquivalent.step (.cycle b ([y] ++ a ++ [x])))

/-- Exchange a rightmost pair while retaining the cut of the input word. -/
theorem exchange_in_context (front middle back : BraidWord (n+1)) (s : Sign)
    (bound : ∀ c ∈ middle ++ (back ++ front), c.index.val < n) :
    ⟨n+1,front ++ ⟨Fin.last n,s⟩ :: (middle ++ ⟨Fin.last n,s.flip⟩ :: back)⟩ ≈ₘ
    ⟨n+1,front ++ ⟨Fin.last n,s.flip⟩ :: (middle ++ ⟨Fin.last n,s⟩ :: back)⟩ := by
  let before := [letter (Fin.last n) s] ++ middle ++ [letter (Fin.last n) s.flip] ++ back
  let after := [letter (Fin.last n) s.flip] ++ middle ++ [letter (Fin.last n) s] ++ back
  have move := exchange middle (back ++ front) s
    (fun c h => bound c (List.mem_append_left _ h))
    (fun c h => bound c (List.mem_append_right _ h))
  have cycled : ⟨n+1,before ++ front⟩ ≈ₘ ⟨n+1,after ++ front⟩ := by
    simpa only [before,after,letter,List.append_assoc] using move
  simpa only [before,after,letter,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
    (MarkovEquivalent.step (.cycle front before)).trans (cycled.trans (.step (.cycle after front)))

/-- Replay an exchange at two zero-based positions in the input word. -/
def exchangeAt (w : BraidWord (n+1)) (first second : Nat) :
    Option {target : BraidWord (n+1) // ⟨n+1,w⟩ ≈ₘ ⟨n+1,target⟩} := do
  let c ← w[first]?
  let front := w.take first
  let middle := (w.drop (first+1)).take (second-first-1)
  let back := w.drop (second+1)
  let outer : Crossing (n+1) := ⟨Fin.last n,c.sign⟩
  let opposite : Crossing (n+1) := ⟨Fin.last n,c.sign.flip⟩
  if shape : w = front ++ [outer] ++ middle ++ [opposite] ++ back then
    if bound : ((middle ++ back ++ front).all fun d => d.index.val < n) = true then
      have within : ∀ d ∈ middle ++ (back ++ front), d.index.val < n := by
        intro d member
        apply of_decide_eq_true (List.all_eq_true.mp bound d _)
        rwa [List.append_assoc]
      let changed := [opposite] ++ middle ++ [outer] ++ back
      some ⟨front ++ changed, by
        rw [shape]
        simpa only [outer,opposite,changed,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
          exchange_in_context front middle back c.sign within⟩
    else none
  else none

/-- Check a flype on a word beginning with its twist block. The second
position is the zero-based index of the singleton crossing. -/
def flypeAt (w : BraidWord (n+1)) (twists second : Nat) :
    Option {target : BraidWord (n+1) // ⟨n+1,w⟩ ≈ₘ ⟨n+1,target⟩} := do
  let c ← w[second]?
  let middle := (w.drop twists).take (second-twists)
  let back := w.drop (second+1)
  let signs := (w.take twists).map Crossing.sign
  let twist := power (Fin.last n) signs
  let outer := letter (Fin.last n) c.sign
  if shape : w = twist ++ middle ++ [outer] ++ back then
    if bound : ((middle ++ back).all fun d => d.index.val < n) = true then
      let within := List.all_eq_true.mp bound
      let changed := [outer] ++ middle ++ twist
      some ⟨changed ++ back, by
        have firstCycle : ⟨n+1,w⟩ ≈ₘ ⟨n+1,back ++ twist ++ middle ++ [outer]⟩ := by
          rw [shape]
          simpa only [List.append_assoc] using
            (MarkovEquivalent.step (.cycle (twist ++ middle ++ [outer]) back))
        have moved := flype back middle c.sign signs
          (fun d hd => of_decide_eq_true (within d (List.mem_append_right _ hd)))
          (fun d hd => of_decide_eq_true (within d (List.mem_append_left _ hd)))
        have lastCycle : ⟨n+1,back ++ [outer] ++ middle ++ twist⟩ ≈ₘ ⟨n+1,changed ++ back⟩ := by
          simpa only [changed, List.append_assoc] using
            (MarkovEquivalent.step (.cycle back changed))
        exact firstCycle.trans (moved.trans lastCycle)⟩
    else none
  else none

end Jones.BraidExchange
