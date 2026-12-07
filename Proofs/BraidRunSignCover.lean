import Proofs.BraidReductionReplay
import Proofs.SignedArtinMoves

/-! A cyclic braid without a short cancellation has constant signs on
each run of a single generator. -/

namespace Jones.BraidRunSigns

open SignedArtin

private def extend (i : Fin n) (w : BraidWord n) : List (BraidWord n) :=
  match w with
  | [] => [[⟨i,.positive⟩],[⟨i,.negative⟩]]
  | c :: _ =>
    if c.index = i then [⟨i,c.sign⟩ :: w]
    else [⟨i,.positive⟩ :: w,⟨i,.negative⟩ :: w]

/-- Signings that are constant on each run of one generator. -/
def signings : List (Fin n) → List (BraidWord n)
  | [] => [[]]
  | i :: rest => (signings rest).flatMap (extend i)

/-- Consecutive opposite signs on one generator give an Artin cancellation. -/
theorem signed_or_cancel (w : BraidWord n) :
    w ∈ signings (w.map Crossing.index) ∨
      ∃ small : BraidWord n, small.length+2 = w.length ∧ Equivalent w small := by
  induction w with
  | nil => exact .inl List.mem_cons_self
  | cons c w ih =>
    rcases ih with eligible | ⟨small,len,move⟩
    · obtain ⟨i,s⟩ := c
      cases w with
      | nil => cases s <;> exact .inl (by simp [signings,extend])
      | cons d w =>
        change (⟨i,s⟩ :: d :: w) ∈ (signings ((d :: w).map Crossing.index)).flatMap (extend i) ∨ _
        by_cases sameIndex : d.index = i
        · by_cases sameSign : d.sign = s
          · exact .inl (List.mem_flatMap.mpr ⟨d :: w,eligible,by simp [extend,sameIndex,sameSign]⟩)
          · have pair : d = ⟨i,s.flip⟩ := by
              cases d with
              | mk j t =>
                change j = i at sameIndex
                subst j
                cases s <;> cases t <;> simp_all [Sign.flip]
            exact .inr ⟨w,by simp,by
              rw [pair]
              exact .step (.context [] w (.cancel i s))⟩
        · exact .inl (List.mem_flatMap.mpr
            ⟨d :: w,eligible,by cases s <;> simp [extend,sameIndex]⟩)
    · exact .inr ⟨c :: small,by simp; omega,by simpa using move.context [c] []⟩

/-- The first and last signs must agree when their indices agree. -/
def seamSigns : BraidWord n → Bool
  | [] => true
  | c :: tail => (c :: tail).getLast?.all fun d => d.index != c.index || d.sign == c.sign

/-- Opposite crossings across the cyclic seam can be brought together and canceled. -/
theorem seam_or_cancel (w : BraidWord n) :
    seamSigns w = true ∨ ∃ small : BraidWord n, small.length+2 = w.length ∧
      MarkovEquivalent ⟨n,w⟩ ⟨n,small⟩ := by
  by_cases ok : seamSigns w = true
  · exact .inl ok
  cases w with
  | nil => simp [seamSigns] at ok
  | cons c tail =>
    cases tail with
    | nil => simp [seamSigns] at ok
    | cons d more =>
      cases h : (d :: more).getLast? with
      | none => simp at h
      | some last =>
        have bad : last.index = c.index ∧ last.sign ≠ c.sign := by
          simpa [seamSigns,List.getLast?_cons_cons,h,Bool.or_eq_true,beq_iff_eq,
            bne_iff_ne] using ok
        obtain ⟨body,equal⟩ := List.getLast?_eq_some_iff.mp h
        have opposite : c = ⟨last.index,last.sign.flip⟩ := by
          obtain ⟨i,s⟩ := c
          obtain ⟨j,t⟩ := last
          cases s <;> cases t <;> simp_all [Sign.flip]
        have move : MarkovEquivalent ⟨n,c :: (body ++ [last])⟩ ⟨n,last :: c :: body⟩ := by
          simpa only [List.cons_append,List.singleton_append,List.nil_append] using
            MarkovEquivalent.step (.cycle (c :: body) [last])
        have cancel : MarkovEquivalent ⟨n,last :: c :: body⟩ ⟨n,body⟩ := by
          rw [opposite]
          exact .step (.artin (.context [] body (.cancel last.index last.sign)))
        exact .inr ⟨body,by simp [equal],equal ▸ move.trans cancel⟩

open BraidReduction


private abbrev SignConstraint := Nat × Nat × Bool

private def assignedSignPair (offset : Nat) (w : BraidWord n) (edge : SignConstraint) : Bool :=
  if edge.1 < offset || edge.2.1 < offset then true else
    (w[edge.1-offset]?).all fun a =>
      (w[edge.2.1-offset]?).all fun b => (a.sign == b.sign) == edge.2.2

private theorem assignedSignPair_tail {edge : SignConstraint} {offset : Nat} {c : Crossing n}
    {w : BraidWord n} (pass : assignedSignPair offset (c :: w) edge = true) :
    assignedSignPair (offset+1) w edge = true := by
  by_cases a : edge.1 < offset+1
  · simp [assignedSignPair,a]
  by_cases b : edge.2.1 < offset+1
  · simp [assignedSignPair,b]
  have aa : edge.1-offset = (edge.1-(offset+1))+1 := by omega
  have bb : edge.2.1-offset = (edge.2.1-(offset+1))+1 := by omega
  have al : ¬ edge.1 < offset := by omega
  have bl : ¬ edge.2.1 < offset := by omega
  simpa [assignedSignPair,al,bl,a,b,aa,bb,List.getElem?_cons_succ] using pass

private def prefixPruned (edges : List SignConstraint) :
    Nat → List (Fin n) → List (BraidWord n)
  | _, [] => [[]]
  | offset, i :: tail =>
    let active := edges.filter fun e => min e.1 e.2.1 == offset
    (prefixPruned edges (offset+1) tail).flatMap fun w =>
      (extend i w).filter fun x => active.all (assignedSignPair offset x)

private theorem extends_tail {i : Fin n} {u w : BraidWord n} (m : w ∈ extend i u) :
    w.tail = u := by
  cases u with
  | nil =>
    simp [extend] at m
    rcases m with rfl | rfl <;> rfl
  | cons c u =>
    by_cases h : c.index = i
    · simp [extend,h] at m
      subst w
      rfl
    · simp [extend,h] at m
      rcases m with rfl | rfl <;> rfl

private theorem prefixPruned_contains {edges : List SignConstraint} {w : BraidWord n}
    {is : List (Fin n)} {offset : Nat} (signedWord : w ∈ signings is)
    (passes : edges.all (assignedSignPair offset w) = true) : w ∈ prefixPruned edges offset is := by
  induction is generalizing w offset with
  | nil => exact signedWord
  | cons i rest ih =>
    obtain ⟨suffix,suffixMember,extended⟩ := List.mem_flatMap.mp signedWord
    have same := extends_tail extended
    have tailPass : edges.all (assignedSignPair (offset+1) suffix) = true := by
      apply List.all_eq_true.mpr
      intro edge inList
      have h := List.all_eq_true.mp passes edge inList
      cases w with
      | nil =>
        cases suffix <;> simp [extend] at extended
        split at extended <;> simp_all
      | cons c w =>
        change w = suffix at same
        rw [← same]
        exact assignedSignPair_tail h
    have activePass : (edges.filter fun e => min e.1 e.2.1 == offset).all
        (assignedSignPair offset w) = true := by
      exact List.all_eq_true.mpr (fun e h => List.all_eq_true.mp passes e (List.mem_filter.mp h).1)
    exact List.mem_flatMap.mpr
      ⟨suffix, ih suffixMember tailPass, List.mem_filter.mpr ⟨extended,activePass⟩⟩

private theorem prefixPruned_signed {edges : List SignConstraint} {w : BraidWord n}
    {is : List (Fin n)} {offset : Nat} (member : w ∈ prefixPruned edges offset is) :
    w ∈ signings is := by
  induction is generalizing w offset with
  | nil => exact member
  | cons i rest ih =>
    obtain ⟨suffix,good,extended⟩ := List.mem_flatMap.mp member
    exact List.mem_flatMap.mpr ⟨suffix,ih good,(List.mem_filter.mp extended).1⟩

private def slotEdges (length : Nat) (slots : List (Nat × Nat × Nat)) : List SignConstraint :=
  slots.flatMap fun (a,b,c) =>
    if a < length ∧ b < length ∧ c < length then [(a,c,true),(a,b,false)] else []

private theorem slotEdges_satisfied {w : BraidWord n} {slots : List (Nat × Nat × Nat)}
    (pass : slots.all (fun ps => !(signsAtSlots w ps)) = true) :
    (slotEdges w.length slots).all (assignedSignPair 0 w) = true := by
  apply List.all_eq_true.mpr
  intro edge member
  obtain ⟨⟨a,b,c⟩,slot,member⟩ := List.mem_flatMap.mp member
  have checked := List.all_eq_true.mp pass _ slot
  change edge ∈ (if a < w.length ∧ b < w.length ∧ c < w.length then
    [(a,c,true),(a,b,false)] else []) at member
  split at member
  next inRange =>
    obtain ⟨aBound,bBound,cBound⟩ := inRange
    simp [signsAtSlots,List.getElem?_eq_getElem aBound,List.getElem?_eq_getElem bBound,
      List.getElem?_eq_getElem cBound, Bool.and_eq_true] at checked
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simp [assignedSignPair,List.getElem?_eq_getElem aBound,List.getElem?_eq_getElem cBound,checked.1]
    · simp [assignedSignPair,List.getElem?_eq_getElem aBound,List.getElem?_eq_getElem bBound,checked.2]
  next => simp at member

private theorem signed_length {w : BraidWord n} {is : List (Fin n)}
    (member : w ∈ signings is) : w.length = is.length := by
  induction is generalizing w with
  | nil => simpa [signings] using congrArg List.length (by simpa [signings] using member : w = [])
  | cons i rest ih =>
    obtain ⟨suffix,suffixMember,extended⟩ := List.mem_flatMap.mp member
    have same := extends_tail extended
    cases w with
    | nil =>
      cases suffix <;> simp [extend] at extended
      split at extended <;> simp_all
    | cons c w =>
      change w = suffix at same
      simp [same, ih suffixMember]


open BraidReduction in
/-- Enumerate run-constant signings while checking the constraints on
the supplied triples as soon as the relevant letters are assigned. -/
def signingsAvoidingSlots (order : List (Fin n)) (slots : List (Nat × Nat × Nat)) :
    List (BraidWord n) :=
  prefixPruned (slotEdges order.length slots) 0 order

open BraidReduction in
theorem mem_signingsAvoidingSlots {order : List (Fin n)} {slots : List (Nat × Nat × Nat)}
    {w : BraidWord n} (input : w ∈ signings order)
    (passes : slots.all (fun ps => !(signsAtSlots w ps)) = true) :
    w ∈ signingsAvoidingSlots order slots :=
  prefixPruned_contains input (signed_length input ▸ slotEdges_satisfied passes)

theorem signings_indices_at_width {order : List (Fin n)}
    {w : BraidWord n} (signed : w ∈ signings order) :
    w.map Crossing.index = order := by
  induction order generalizing w with
  | nil =>
    have wordEmpty : w = [] := by simpa [signings] using signed
    simp [wordEmpty]
  | cons i order ih =>
    obtain ⟨suffix,marked,row⟩ := List.mem_flatMap.mp signed
    have unchanged := ih marked
    cases suffix with
    | nil =>
      change w ∈ [[⟨i,.positive⟩],[⟨i,.negative⟩]] at row
      simp only [List.mem_cons, List.not_mem_nil, or_false] at row
      rcases row with rfl | rfl <;> simp [← unchanged]
    | cons c tail =>
      change w ∈ (if c.index = i then [⟨i,c.sign⟩ :: c :: tail]
        else [⟨i,.positive⟩ :: c :: tail, ⟨i,.negative⟩ :: c :: tail]) at row
      split at row
      next =>
        simp only [List.mem_singleton] at row
        subst w
        simp [← unchanged]
      next =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at row
        rcases row with rfl | rfl <;> simp [← unchanged]

theorem signings_indices {order : List (Fin 4)}
    {w : BraidWord 4} (signed : w ∈ signings order) : w.map Crossing.index = order :=
  signings_indices_at_width signed

theorem signingsAvoidingSlots_indices {order : List (Fin n)} {slots : List (Nat × Nat × Nat)}
    {w : BraidWord n} (input : w ∈ signingsAvoidingSlots order slots) :
    w.map Crossing.index = order := signings_indices_at_width (prefixPruned_signed input)

theorem signings_of_signingsAvoidingSlots {order : List (Fin n)} {slots : List (Nat × Nat × Nat)}
    {w : BraidWord n} (input : w ∈ signingsAvoidingSlots order slots) : w ∈ signings order :=
  prefixPruned_signed input

/-- Every suffix of a run-constant signing is a signing of the corresponding suffix. -/
theorem drop_mem_signings {order : List (Fin n)} {w : BraidWord n}
    (member : w ∈ signings order) (k : Nat) : w.drop k ∈ signings (order.drop k) := by
  induction k generalizing order w with
  | zero => exact member
  | succ k ih =>
    cases order with
    | nil =>
      have empty : w = [] := by simpa [signings] using member
      simp [empty,signings]
    | cons i order =>
      obtain ⟨suffix,signing,extended⟩ := List.mem_flatMap.mp member
      cases w with
      | nil =>
        have form := signings_indices_at_width member
        simp at form
      | cons c rest =>
        have same : rest = suffix := extends_tail extended
        subst rest
        exact ih signing

/-- Check the equality of signs on every pair of consecutive equal generators. -/
def constantRuns : BraidWord n → Bool
  | a :: b :: rest => (a.index != b.index || a.sign == b.sign) && constantRuns (b :: rest)
  | _ => true

theorem constantRuns_of_mem_signings {order : List (Fin n)} {w : BraidWord n}
    (member : w ∈ signings order) : constantRuns w = true := by
  induction order generalizing w with
  | nil =>
    have empty : w = [] := by simpa [signings] using member
    simp [empty,constantRuns]
  | cons i order ih =>
    obtain ⟨suffix,signing,extended⟩ := List.mem_flatMap.mp member
    have tail := ih signing
    cases suffix with
    | nil =>
      simp [extend] at extended
      rcases extended with rfl | rfl <;> rfl
    | cons c rest =>
      by_cases same : c.index = i
      · simp [extend,same] at extended
        subst w
        simp [constantRuns,tail]
      · simp [extend,same] at extended
        rcases extended with rfl | rfl <;> simp [constantRuns,Ne.symm same,tail]

end Jones.BraidRunSigns
