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

/-- The target and soundness proof of a fixed-width replay. -/
structure Reached (word : BraidWord n) where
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

/-- Execute a fixed-width replay and return the certified target. -/
def replay (word : BraidWord n) : List (Edit n) → Option (Reached word)
  | [] => some ⟨word,.refl _⟩
  | edit :: rest => do
    let ⟨next,move⟩ ← perform word edit
    let ⟨target,tail⟩ ← replay next rest
    return ⟨target,move.trans tail⟩

/-- A certificate succeeds when replay reaches the specified target. -/
def check (source target : BraidWord n) (edits : List (Edit n)) : Bool :=
  (replay source edits).any fun result => decide (result.target = target)

/-- The checker proves the Markov equivalence whenever it accepts. -/
theorem check_sound {source target : BraidWord n} {edits : List (Edit n)}
    (accepted : check source target edits = true) :
    MarkovEquivalent ⟨n,source⟩ ⟨n,target⟩ := by
  cases h : replay source edits with
  | none => simp [check,h] at accepted
  | some result =>
    have same : result.target = target := by simpa [check,h] using accepted
    simpa only [same] using result.sound

/-- Check the result of a fixed-width certificate against a Boolean condition. -/
def checkTo (source : BraidWord n) (goal : BraidWord n → Bool) (edits : List (Edit n)) : Bool :=
  (replay source edits).any fun result => goal result.target

/-- An accepted certificate reaches a word satisfying the condition. -/
theorem checkTo_sound {source : BraidWord n} {goal : BraidWord n → Bool} {edits : List (Edit n)}
    (accepted : checkTo source goal edits = true) :
    ∃ target : BraidWord n, MarkovEquivalent ⟨n,source⟩ ⟨n,target⟩ ∧ goal target = true := by
  cases h : replay source edits with
  | none => simp [checkTo,h] at accepted
  | some result => exact ⟨result.target,result.sound,by simpa [checkTo,h] using accepted⟩

private def exposureIndices {w : BraidWord n} (e : Exposure w) : Fin n × List (Fin n) :=
  (e.crossing.index, e.rest.map Crossing.index)

private theorem expose_indices {u v : BraidWord n}
    (same : u.map Crossing.index = v.map Crossing.index) (pos : Nat) :
    (expose n pos u).map exposureIndices = (expose n pos v).map exposureIndices := by
  induction pos generalizing u v with
  | zero =>
    cases u <;> cases v <;> simp_all [expose, exposureIndices]
  | succ pos ih =>
    cases u with
    | nil => cases v <;> simp_all [expose]
    | cons a u =>
      cases v with
      | nil => simp at same
      | cons b v =>
        simp only [List.map_cons, List.cons.injEq] at same
        have tails := ih same.2
        cases hu : expose n pos u with
        | none =>
          cases hv : expose n pos v with
          | none => simp [expose, hu, hv]
          | some e => simp [hu, hv] at tails
        | some eu =>
          cases hv : expose n pos v with
          | none => simp [hu, hv] at tails
          | some ev =>
            simp only [hu, hv, Option.map_some, Option.some.injEq, exposureIndices, Prod.mk.injEq] at tails
            by_cases far : a.index.val + 1 < eu.crossing.index.val ∨ eu.crossing.index.val + 1 < a.index.val
            · have farV := far
              rw [same.1, tails.1] at farV
              simp [expose, hu, hv, farV, exposureIndices, same.1, tails.1, tails.2]
            · have farV := far
              rw [same.1, tails.1] at farV
              simp [expose, hu, hv, far, farV]

private theorem replacement_indices {i j : Fin n} {l m r : Sign}
    {adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val}
    {out : {w : BraidWord n // Equivalent [⟨i,l⟩,⟨j,m⟩,⟨i,r⟩] w}}
    (someOut : braidReplacement i j l m r adjacent = some out) :
    out.val.map Crossing.index = [j,i,j] := by
  cases l <;> cases m <;> cases r <;> simp [braidReplacement] at someOut
  all_goals subst out
  all_goals rfl


private theorem transfer_exposure {u v : BraidWord n} (same : u.map Crossing.index = v.map Crossing.index)
    {pos : Nat} {e : Exposure u} (found : expose n pos u = some e) :
    ∃ f : Exposure v, expose n pos v = some f ∧
      e.crossing.index = f.crossing.index ∧ e.rest.map Crossing.index = f.rest.map Crossing.index := by
  have projected := expose_indices same pos
  cases h : expose n pos v with
  | none => simp [found, h] at projected
  | some f =>
    exact ⟨f, rfl, by simpa [found, h, exposureIndices] using projected⟩

private theorem checkTo_cycle_then (w : BraidWord n) (goal : BraidWord n → Bool)
    (cut : Nat) (edit : Edit n) :
    checkTo w goal [.cycle cut,edit] =
      (perform (w.drop cut ++ w.take cut) edit).any (fun result => goal result.target) := by
  have move : MarkovEquivalent ⟨n,w⟩ ⟨n,w.drop cut ++ w.take cut⟩ := by
    have step := MarkovStep.cycle (w.take cut) (w.drop cut)
    rw [List.take_append_drop] at step
    exact .step step
  have cycle : perform w (.cycle cut) = some ⟨w.drop cut ++ w.take cut,move⟩ := rfl
  simp only [checkTo,replay,cycle]
  cases h : perform (w.drop cut ++ w.take cut) edit <;> simp [h]

private theorem exposure_data {w : BraidWord n} {pos : Nat} {e : Exposure w}
    (found : expose n pos w = some e) :
    w[pos]? = some e.crossing ∧ w.eraseIdx pos = e.rest := by
  induction pos generalizing w with
  | zero =>
    cases w <;> simp [expose] at found
    subst e
    exact ⟨rfl,rfl⟩
  | succ pos ih =>
    cases w with
    | nil => simp [expose] at found
    | cons a w =>
      cases h : expose n pos w with
      | none => simp [expose, h] at found
      | some r =>
        by_cases far : a.index.val + 1 < r.crossing.index.val ∨ r.crossing.index.val + 1 < a.index.val
        · simp only [expose, h, bind, Option.bind, far, dite_true, Option.some.injEq] at found
          subst e
          obtain ⟨index, rest⟩ := ih h
          simp [List.eraseIdx, index, rest]
        · simp [expose, h, far] at found

/-- Only the two alternating sign patterns prevent a braid relation
whose three generator positions were checked in the unsigned word. -/
def braidSigns (w : BraidWord n) (i j k : Nat) : Bool :=
  let middle := w.eraseIdx i
  let tail := middle.eraseIdx j
  (do
    let a ← w[i]?
    let b ← middle[j]?
    let c ← tail[k]?
    return !(a.sign == c.sign && a.sign != b.sign)).getD false

private theorem replacement_exists_of_signs (i j : Fin n) (l m r : Sign)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (allowed : (!(l == r && l != m)) = true) :
    ∃ move, braidReplacement i j l m r adjacent = some move := by
  cases l <;> cases m <;> cases r <;> first | exact ⟨_,rfl⟩ | contradiction

private theorem braid_transfer_of_signs {u v : BraidWord n}
    (same : u.map Crossing.index = v.map Crossing.index)
    (i j k : Nat) {p : Reached u} (hu : perform u (.braid i j k) = some p)
    (signs : braidSigns v i j k = true) :
    ∃ q : Reached v, perform v (.braid i j k) = some q ∧
      p.target.map Crossing.index = q.target.map Crossing.index := by
  simp only [perform] at hu ⊢
  cases a : expose n i u with
  | none => simp [a] at hu
  | some ua =>
    obtain ⟨va, a', aIndex, aRest⟩ := transfer_exposure same a
    simp only [a, a', bind, Option.bind] at hu ⊢
    cases b : expose n j ua.rest with
    | none => simp [b] at hu
    | some ub =>
      obtain ⟨vb, b', bIndex, bRest⟩ := transfer_exposure aRest b
      simp only [b, b'] at hu ⊢
      cases c : expose n k ub.rest with
      | none => simp [c] at hu
      | some uc =>
        obtain ⟨vc, c', cIndex, rest⟩ := transfer_exposure bRest c
        simp only [c, c'] at hu ⊢
        by_cases eq : uc.crossing.index = ua.crossing.index
        · have eq' : vc.crossing.index = va.crossing.index := cIndex.symm.trans (eq.trans aIndex)
          simp only [eq, eq', dite_true] at hu ⊢
          by_cases adj : ua.crossing.index.val + 1 = ub.crossing.index.val ∨
              ub.crossing.index.val + 1 = ua.crossing.index.val
          · have adj' := adj
            rw [aIndex, bIndex] at adj'
            simp only [adj, adj', dite_true] at hu ⊢
            obtain ⟨readA, restA⟩ := exposure_data a'
            obtain ⟨readB, restB⟩ := exposure_data b'
            obtain ⟨readC, _⟩ := exposure_data c'
            simp only [braidSigns, readA, restA, readB, restB, readC, bind, Option.bind, Pure.pure,
              Option.getD_some] at signs
            obtain ⟨_, replacement⟩ := replacement_exists_of_signs _ _ _ _ _ adj' signs
            simp only [replacement, Pure.pure]
            refine ⟨_,rfl,?_⟩
            cases huR : braidReplacement ua.crossing.index ub.crossing.index
                ua.crossing.sign ub.crossing.sign uc.crossing.sign adj with
            | none => simp [huR] at hu
            | some uReplacement =>
              simp only [huR, Pure.pure, Option.some.injEq] at hu
              rw [← hu]
              simp only [List.map_append, replacement_indices huR, replacement_indices replacement,
                aIndex, bIndex, rest]
          · simp [adj] at hu
        · simp [eq] at hu

/-- A recipe already checked on the unsigned word needs only three sign
lookups to decide whether it gives the same drop in the block order. -/
theorem checkTo_cycle_braid_of_signs {u v : BraidWord n}
    (same : u.map Crossing.index = v.map Crossing.index)
    (cut i j k : Nat) {g h : BraidWord n → Bool}
    (goals : ∀ p q : BraidWord n, p.map Crossing.index = q.map Crossing.index → g p = h q)
    (positive : checkTo u g [.cycle cut,.braid i j k] = true)
    (signs : braidSigns (v.drop cut ++ v.take cut) i j k = true) :
    checkTo v h [.cycle cut,.braid i j k] = true := by
  simp only [checkTo_cycle_then] at positive ⊢
  cases hu : perform (u.drop cut ++ u.take cut) (.braid i j k) with
  | none => simp [hu] at positive
  | some p =>
    have rotated : (u.drop cut ++ u.take cut).map Crossing.index =
        (v.drop cut ++ v.take cut).map Crossing.index := by
      simp [List.map_append, List.map_take, List.map_drop, same]
    obtain ⟨q,hv,target⟩ := braid_transfer_of_signs rotated i j k hu signs
    simp only [hu,hv,Option.any_some] at positive ⊢
    exact (goals _ _ target).symm.trans positive

private def triplet {α : Type} (w : List α) (i j k : Nat) : Option (α × α × α) := do
  let a ← w[i]?
  let w := w.eraseIdx i
  let b ← w[j]?
  let c ← (w.eraseIdx j)[k]?
  return (a,b,c)

private theorem braidSigns_as_triplet (w : BraidWord n) (i j k : Nat) :
    braidSigns w i j k = (triplet w i j k).any (fun (a,b,c) => !(a.sign == c.sign && a.sign != b.sign)) := by
  simp only [braidSigns,triplet]
  cases ha : w[i]? <;> cases hb : (w.eraseIdx i)[j]? <;>
    cases hc : ((w.eraseIdx i).eraseIdx j)[k]? <;> simp [Option.bind]

private theorem map_eraseIdx_aux {α β : Type} (f : α → β) (w : List α) (i : Nat) :
    (w.map f).eraseIdx i = (w.eraseIdx i).map f := by
  simp only [List.eraseIdx_eq_take_drop_succ,List.map_append,List.map_take,List.map_drop]

private theorem triplet_map {α β : Type} (f : α → β) (w : List α) (i j k : Nat) :
    triplet (w.map f) i j k = (triplet w i j k).map (fun (a,b,c) => (f a,f b,f c)) := by
  simp only [triplet,map_eraseIdx_aux,List.getElem?_map]
  cases ha : w[i]? <;> cases hb : (w.eraseIdx i)[j]? <;>
    cases hc : ((w.eraseIdx i).eraseIdx j)[k]? <;> simp [Option.bind]

private theorem slots_as_optional (w : List α) :
    (List.range w.length).map (fun i => w[i]?) = w.map some := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have lt : j < w.length := by simpa using hj
    simp [lt]

/-- Positions in the original word of the letters exposed by a cycle and braid recipe. -/
def braidSlots (length cut i j k : Nat) : Option (Nat × Nat × Nat) :=
  let slots := List.range length
  triplet (slots.drop cut ++ slots.take cut) i j k

/-- Test admissibility of a signed Artin rewrite using precomputed positions. -/
def signsAtSlots (w : BraidWord n) (slots : Nat × Nat × Nat) : Bool :=
  let check := do
    let a ← w[slots.1]?
    let b ← w[slots.2.1]?
    let c ← w[slots.2.2]?
    return !(a.sign == c.sign && a.sign != b.sign)
  check.getD false

theorem signsAtSlots_correct (w : BraidWord n) (cut i j k : Nat) (slots : Nat × Nat × Nat)
    (computed : braidSlots w.length cut i j k = some slots) :
    signsAtSlots w slots = braidSigns (w.drop cut ++ w.take cut) i j k := by
  unfold braidSlots at computed
  have mapped := triplet_map (fun t => w[t]?) ((List.range w.length).drop cut ++ (List.range w.length).take cut) i j k
  rw [computed] at mapped
  rw [List.map_append, List.map_drop, List.map_take, slots_as_optional,
    ← List.map_drop, ← List.map_take, ← List.map_append, triplet_map] at mapped
  rcases slots with ⟨p,q,r⟩
  cases h : triplet (w.drop cut ++ w.take cut) i j k with
  | none => simp [h] at mapped
  | some abc =>
    obtain ⟨a,b,c⟩ := abc
    have equality : (some a,some b,some c) = (w[p]?,w[q]?,w[r]?) := by simpa [h] using mapped
    obtain ⟨ap,rest⟩ := Prod.mk.inj equality
    obtain ⟨bq,cr⟩ := Prod.mk.inj rest
    simp [signsAtSlots, ← ap, ← bq, ← cr, braidSigns_as_triplet, h]

end Jones.BraidReduction
