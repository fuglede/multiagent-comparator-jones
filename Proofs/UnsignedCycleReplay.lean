import Proofs.UnsignedProjectionLift

/-! A sequence of exposed-head cycles on unsigned words lifts to
the original signed word and preserves its crossings. -/

namespace Jones.AdjacentProjection

open SignedArtin

/-- Natural-number indices of all crossings, in word order. -/
def unsigned (w : BraidWord n) : List Nat := w.map (·.index.val)

/-- Read a bounded natural-number word as a word of finite indices. -/
def decodeIndices (n : Nat) (w : List Nat) : List (Fin n) :=
  w.filterMap fun i => if h : i < n then some ⟨i,h⟩ else none

theorem val_decodeIndices (n : Nat) (w : List Nat) (bound : ∀ i ∈ w, i < n) :
    (decodeIndices n w).map Fin.val = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have inside := bound i List.mem_cons_self
    have step : decodeIndices n (i :: w) = ⟨i,inside⟩ :: decodeIndices n w := by
      simp [decodeIndices,inside]
    rw [step,List.map_cons,ih (fun a h => bound a (List.mem_cons_of_mem _ h))]

/-- Passing to natural-number indices does not change generator counts. -/
theorem count_unsigned (w : BraidWord n) (i : Fin n) :
    (unsigned w).count i.val = (w.map Crossing.index).count i := by
  rw [unsigned]
  simp only [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro c _
  simpa only [Function.comp_apply,beq_iff_eq] using (Fin.ext_iff (a := c.index) (b := i)).symm

private theorem count_val (w : List (Fin n)) (i : Fin n) :
    (w.map Fin.val).count i.val = w.count i := by
  simp only [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro c _
  simpa only [Function.comp_apply,beq_iff_eq] using (Fin.ext_iff (a := c) (b := i)).symm

/-- When counts and adjacent traces agree, rearrange the signed word
to realize the given natural-number word. -/
theorem lift_unsigned_word (w : BraidWord n) (order : List Nat)
    (bound : ∀ i ∈ order, i < n)
    (counts : ∀ i < n, order.count i = (unsigned w).count i)
    (traces : ∀ k, 0 < k → k < n →
      OverlapPartition.unsignedAdjacentTrace k order =
        OverlapPartition.unsignedAdjacentTrace k (unsigned w)) :
    ∃ word : BraidWord n, unsigned word = order ∧ word.Perm w ∧ Equivalent w word := by
  let decoded := decodeIndices n order
  have values : decoded.map Fin.val = order := val_decodeIndices n order bound
  have count (i : Fin n) : decoded.count i = (w.map Crossing.index).count i := by
    rw [← count_val decoded i,values,counts _ i.isLt,count_unsigned]
  have trace (k : Nat) (positive : 0 < k) (inside : k < n) :
      OverlapPartition.unsignedAdjacentTrace k (decoded.map Fin.val) =
        OverlapPartition.unsignedAdjacentTrace k ((w.map Crossing.index).map Fin.val) := by
    simpa only [values,unsigned,List.map_map,Function.comp_def] using traces k positive inside
  obtain ⟨word,orderEq,perm,move⟩ := lift_unsigned_projections w decoded
    (indexProject_eq_of_counts_and_traces count trace)
  exact ⟨word,by simpa only [unsigned,List.map_map,Function.comp_def] using
    (congrArg (List.map Fin.val) orderEq).trans values,perm,move⟩

private def pullIndex : Nat → List Nat → Option (Nat × List Nat)
  | _, [] => none
  | 0, c :: w => some (c,w)
  | k+1, c :: w => do
    let (d,rest) ← pullIndex k w
    if c+1 < d ∨ d+1 < c then some (d,c :: rest) else none

/-- Expose the crossing at a zero-based position through preceding
distant crossings and cycle it to the end of the word. -/
def unsignedCycle (position : Nat) (w : List Nat) : Option (List Nat) :=
  (pullIndex position w).map fun (i,rest) => rest ++ [i]

private theorem pull_lift (position : Nat) (w : BraidWord n) (i : Nat) (rest : List Nat)
    (accepted : pullIndex position (unsigned w) = some (i,rest)) :
    ∃ c : Crossing n, ∃ tail : BraidWord n, c.index.val = i ∧ unsigned tail = rest ∧
      (c :: tail).Perm w ∧ Equivalent w (c :: tail) := by
  induction position generalizing w i rest with
  | zero =>
    cases w with
    | nil => simp [unsigned,pullIndex] at accepted
    | cons c tail =>
      have eq : (c.index.val,unsigned tail) = (i,rest) := Option.some.inj accepted
      exact ⟨c,tail,congrArg Prod.fst eq,congrArg Prod.snd eq,.refl _,.refl _⟩
  | succ k ih =>
    cases w with
    | nil => simp [unsigned,pullIndex] at accepted
    | cons c tail =>
      change (do
        let (d,rem) ← pullIndex k (unsigned tail)
        if c.index.val+1 < d ∨ d+1 < c.index.val then some (d,c.index.val :: rem) else none) = some (i,rest)
        at accepted
      cases pulled : pullIndex k (unsigned tail) with
      | none => simp [pulled] at accepted
      | some found =>
        obtain ⟨d,rem⟩ := found
        rw [pulled] at accepted
        change (if c.index.val+1 < d ∨ d+1 < c.index.val then some (d,c.index.val :: rem)
          else none) = some (i,rest) at accepted
        split at accepted
        next apart =>
          obtain ⟨a,ws,val,remaining,perm,move⟩ := ih tail d rem pulled
          have eq := Option.some.inj accepted
          obtain rfl := congrArg Prod.fst eq
          obtain rfl := congrArg Prod.snd eq
          have far : c.index.val+1 < a.index.val ∨ a.index.val+1 < c.index.val := by simpa [val] using apart
          have swap : Equivalent (c :: a :: ws) (a :: c :: ws) := by
            cases c
            cases a
            exact (commute_signed _ _ _ _ far).context [] ws
          have start : Equivalent (c :: tail) (c :: a :: ws) := by
            simpa only [List.append_nil,List.singleton_append] using move.context [c] []
          refine ⟨a,c :: ws,val,by change c.index.val :: unsigned ws = _; rw [remaining],?_,start.trans swap⟩
          exact (List.Perm.swap c a ws).trans (perm.cons c)
        next no => simp at accepted

/-- An accepted unsigned cycle lifts to a signed Markov equivalence
that preserves the multiset of signed crossings. -/
theorem unsignedCycle_sound (w : BraidWord n) (position : Nat) (order : List Nat)
    (accepted : unsignedCycle position (unsigned w) = some order) :
    ∃ word : BraidWord n, unsigned word = order ∧ word.Perm w ∧
      MarkovEquivalent ⟨n,w⟩ ⟨n,word⟩ := by
  cases h : pullIndex position (unsigned w) with
  | none => simp [unsignedCycle,h] at accepted
  | some pair =>
    obtain ⟨i,rest⟩ := pair
    have eq : rest ++ [i] = order := by simpa [unsignedCycle,h] using accepted
    obtain ⟨c,tail,val,remaining,perm,move⟩ := pull_lift position w i rest h
    refine ⟨tail ++ [c],?_,?_,move.markov.trans (.step (.cycle [c] tail))⟩
    · have widens : unsigned (tail ++ [c]) = unsigned tail ++ [c.index.val] := by simp [unsigned]
      exact widens.trans (by rwa [remaining,val])
    · exact (List.perm_append_comm (l₁ := tail) (l₂ := [c])).trans perm

/-- Replay a list of positions, each in the word produced by the
previous cycle. -/
def replayCycles : List Nat → List Nat → Option (List Nat)
  | [], w => some w
  | position :: rest, w => (unsignedCycle position w).bind (replayCycles rest)

/-- A successful replay lifts to a Markov equivalence with the same
multiset of signed crossings. -/
theorem replayCycles_sound (edits : List Nat) (w : BraidWord n) (order : List Nat)
    (accepted : replayCycles edits (unsigned w) = some order) :
    ∃ word : BraidWord n, unsigned word = order ∧ word.Perm w ∧
      MarkovEquivalent ⟨n,w⟩ ⟨n,word⟩ := by
  induction edits generalizing w with
  | nil =>
    exact ⟨w,Option.some.inj accepted,.refl _,.refl _⟩
  | cons position rest ih =>
    cases cycle : unsignedCycle position (unsigned w) with
    | none => simp [replayCycles,cycle] at accepted
    | some next =>
      obtain ⟨middle,indexMiddle,permMiddle,moveMiddle⟩ := unsignedCycle_sound w position next cycle
      have later : replayCycles rest (unsigned middle) = some order := by
        simpa [replayCycles,cycle,indexMiddle] using accepted
      obtain ⟨word,indices,perm,move⟩ := ih middle later
      exact ⟨word,indices,perm.trans permMiddle,moveMiddle.trans move⟩

end Jones.AdjacentProjection
