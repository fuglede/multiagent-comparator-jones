import Proofs.SixGapPassOrders

/-!
# Cyclic normalization of two passes at six gaps

Moving a generator from the start of both passes to their end swaps
its two signs. This cyclic Markov move is available whenever the
earlier generators are all distant. A short unsigned check shows
that these moves reach increasing order from every representative.
-/

namespace Jones.AdjacentProjection

open SignedArtin SignedBraidStairs

private abbrev Order := List (Fin 6)
private abbrev Signs := Fin 6 → Sign

/-- Two passes through the same generator order with separate signs. -/
def twoPassBraid (order : Order) (first last : Signs) : Braid :=
  ⟨6,signedWord first order ++ signedWord last order⟩

private def swapAt (own other : Signs) (index : Fin 6) : Signs :=
  fun i => if i = index then other i else own i

private def apart (i j : Fin 6) : Bool := !decide (Near i j)

private def moveToEnd (i : Fin 6) (order : Order) : Option Order :=
  let pre := order.takeWhile (· != i)
  match order.dropWhile (· != i) with
  | [] => none
  | j :: post =>
    if i == j && pre.all (apart i) then some (pre ++ post ++ [i]) else none

private theorem moveToEnd_split (i : Fin 6) (order next : Order)
    (move : moveToEnd i order = some next) :
    ∃ pre post : Order, order = pre ++ i :: post ∧ next = pre ++ post ++ [i] ∧
      ∀ j ∈ pre, i.val+1 < j.val ∨ j.val+1 < i.val := by
  let pre := order.takeWhile (· != i)
  cases tail : order.dropWhile (· != i) with
  | nil => simp [moveToEnd,tail] at move
  | cons j post =>
    have step : (if i == j && pre.all (apart i) then some (pre ++ post ++ [i]) else none) = some next := by
      simpa only [moveToEnd,tail,pre] using move
    split at step
    next yes =>
      have pair : (i == j) = true ∧ pre.all (apart i) = true := by
        simpa only [Bool.and_eq_true] using yes
      have ji := beq_iff_eq.mp pair.1
      have hpre := pair.2
      subst j
      have full : order = pre ++ i :: post := by
        simpa [pre,tail] using (List.takeWhile_append_dropWhile (l := order) (p := (· != i))).symm
      exact ⟨pre,post,full,(Option.some.inj step).symm,fun j hj => by
        have h := List.all_eq_true.mp hpre j hj
        have far : ¬ Near i j := by simpa [apart] using h
        unfold Near at far
        omega⟩
    next no => simp at step

private theorem signedWord_swapAt_eq (f g : Signs) (i : Fin 6) (order : Order) (absent : i ∉ order) :
    signedWord (swapAt f g i) order = signedWord f order := by
  apply List.map_congr_left
  intro j hj
  have ne : j ≠ i := fun same => absent (same ▸ hj)
  simp [swapAt,ne]

private theorem moveToEnd_sound (i : Fin 6) (order next : Order)
    (move : moveToEnd i order = some next) (once : ∀ j : Fin 6, order.count j = 1)
    (first last : Signs) :
    MarkovEquivalent (twoPassBraid order first last)
      (twoPassBraid next (swapAt first last i) (swapAt last first i)) ∧
      ∀ j : Fin 6, next.count j = 1 := by
  obtain ⟨pre,post,rfl,rfl,far⟩ := moveToEnd_split i order next move
  have absent : i ∉ pre ++ post := by
    intro member
    have pos := List.count_pos_iff.mpr member
    have eq := once i
    simp only [List.count_append,List.count_cons_self] at eq pos
    omega
  have sameOrder : (pre ++ post ++ [i]).Perm (pre ++ i :: post) := by
    simpa only [List.append_assoc,List.singleton_append] using (List.perm_append_comm (l₁ := post) (l₂ := [i])).append_left pre
  refine ⟨?_,fun j => (sameOrder.count_eq j).trans (once j)⟩
  let F := signedWord first (pre ++ post)
  let L := signedWord last (pre ++ post)
  let a : Crossing 6 := ⟨i,first i⟩
  let b : Crossing 6 := ⟨i,last i⟩
  have slide (s : Signs) : Equivalent (signedWord s (pre ++ i :: post))
      (⟨i,s i⟩ :: signedWord s (pre ++ post)) := by
    have swap := commute_words (signedWord s pre) [⟨i,s i⟩] (by
      intro c hc d hd
      rw [List.mem_singleton.mp hd]
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
      exact (far k hk).symm)
    have step := swap.context [] (signedWord s post)
    simpa only [signedWord,List.map_append,List.map_cons,List.map_nil,List.nil_append,
      List.append_assoc,List.cons_append] using step
  have grouped : MarkovEquivalent (twoPassBraid (pre ++ i :: post) first last)
      ⟨6,a :: (F ++ b :: L)⟩ := by
    have moveF := (slide first).context [] (signedWord last (pre ++ i :: post))
    have moveL := (slide last).context (a :: F) []
    have grouped := moveF.trans (by
      simpa only [a,F,b,L,List.append_nil,List.cons_append,List.nil_append] using moveL)
    simpa only [twoPassBraid,a,F,b,L,List.nil_append,List.cons_append] using grouped.markov
  have rotate : MarkovEquivalent ⟨6,a :: (F ++ b :: L)⟩ ⟨6,(F ++ [b]) ++ (L ++ [a])⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      MarkovEquivalent.step (.cycle [a] (F ++ b :: L))
  have words : (twoPassBraid (pre ++ post ++ [i]) (swapAt first last i) (swapAt last first i)).word =
      (F ++ [b]) ++ (L ++ [a]) := by
    change signedWord (swapAt first last i) ((pre ++ post) ++ [i]) ++
      signedWord (swapAt last first i) ((pre ++ post) ++ [i]) = _
    have append (s : Signs) (u v : Order) :
        signedWord s (u ++ v) = signedWord s u ++ signedWord s v := List.map_append ..
    rw [append (swapAt first last i) (pre ++ post) [i],append (swapAt last first i) (pre ++ post) [i],
      signedWord_swapAt_eq first last i _ absent,signedWord_swapAt_eq last first i _ absent]
    simp [F,L,a,b,signedWord,swapAt]
  apply grouped.trans
  change MarkovEquivalent _ ⟨6,(twoPassBraid (pre ++ post ++ [i])
    (swapAt first last i) (swapAt last first i)).word⟩
  rw [words]
  exact rotate

private def reversedLeft (order : Order) (i : Fin 6) : Bool :=
  if small : 0 < i.val then
    let pred : Fin 6 := ⟨i.val-1,by have := i.isLt; omega⟩
    (order.filter (fun k => k == pred || k == i)).head? == some i
  else false

private def chooseMove (order : Order) : Option (Fin 6) :=
  (List.finRange 6).reverse.find? (reversedLeft order)

private def normalizeCheck : Nat → Order → Bool
  | 0, order => order == List.finRange 6
  | fuel+1, order =>
    if order == List.finRange 6 then true
    else
      match (chooseMove order).bind (moveToEnd · order) with
      | none => false
      | some next => normalizeCheck fuel next

private theorem unsigned_check : sixGapOrders.all (normalizeCheck 15) = true := by
  decide +kernel

private theorem normalizeCheck_sound (fuel : Nat) (order : Order)
    (accepted : normalizeCheck fuel order = true) (once : ∀ i : Fin 6, order.count i = 1)
    (first last : Signs) :
    ∃ first' last' : Signs,
      MarkovEquivalent (twoPassBraid order first last) (twoPassBraid (List.finRange 6) first' last') ∧
      ∀ i : Fin 6, ∀ s : Sign, first i = s → last i = s → first' i = s ∧ last' i = s := by
  induction fuel generalizing order first last with
  | zero =>
    have eq : order = List.finRange 6 := beq_iff_eq.mp accepted
    subst order
    exact ⟨first,last,.refl _,fun _ _ h₁ h₂ => ⟨h₁,h₂⟩⟩
  | succ fuel ih =>
    by_cases done : order = List.finRange 6
    · subst order
      exact ⟨first,last,.refl _,fun _ _ h₁ h₂ => ⟨h₁,h₂⟩⟩
    cases hc : chooseMove order with
    | none => simp [normalizeCheck,done,hc] at accepted
    | some i =>
      cases hm : moveToEnd i order with
      | none => simp [normalizeCheck,done,hc,hm] at accepted
      | some next =>
        have ok : normalizeCheck fuel next = true := by simpa [normalizeCheck,done,hc,hm] using accepted
        obtain ⟨step,counts⟩ := moveToEnd_sound i order next hm once first last
        obtain ⟨f,l,move,stable⟩ := ih next ok counts (swapAt first last i) (swapAt last first i)
        refine ⟨f,l,step.trans move,fun j s h₁ h₂ => stable j s ?_ ?_⟩ <;> simp [swapAt,h₁,h₂]

/-- Every representative order for the two passes can be normalized to
increasing order by cyclic Markov moves and distant commutations.
Generators with equal signs in both passes retain that sign. -/
theorem normalize_sixGap_pass_order (order : Order) (listed : order ∈ sixGapOrders) (first last : Signs) :
    ∃ first' last' : Signs,
      MarkovEquivalent (twoPassBraid order first last) (twoPassBraid (List.finRange 6) first' last') ∧
      ∀ i : Fin 6, ∀ s : Sign, first i = s → last i = s → first' i = s ∧ last' i = s :=
  normalizeCheck_sound 15 order (List.all_eq_true.mp unsigned_check order listed)
    (sixGapOrders_count order listed) first last

/-- After narrowing moves and cyclic normalization, the only doubled
seven-strand words still to check use two increasing passes with
opposite fixed signs at the two boundary pairs. -/
theorem seven_strand_increasing_pass_reduction (w : BraidWord 6) (knot : IsKnot ⟨6,w⟩)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 6, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small) ∨
    ∃ first last : Signs, ∃ left right : Sign,
      first 0 = left ∧ first 1 = left.flip ∧ first 4 = right.flip ∧ first 5 = right ∧
      last 0 = left ∧ last 1 = left.flip ∧ last 4 = right.flip ∧ last 5 = right ∧
      MarkovEquivalent ⟨6,w⟩ (twoPassBraid (List.finRange 6) first last) := by
  rcases seven_strand_pass_reduction w knot unit double with move |
    ⟨order,listed,first,last,left,right,hf0,hf1,hf4,hf5,hl0,hl1,hl4,hl5,move⟩
  · exact .inl move
  obtain ⟨f,l,normalize,stable⟩ := normalize_sixGap_pass_order order listed first last
  obtain ⟨f0,l0⟩ := stable 0 left hf0 hl0
  obtain ⟨f1,l1⟩ := stable 1 left.flip hf1 hl1
  obtain ⟨f4,l4⟩ := stable 4 right.flip hf4 hl4
  obtain ⟨f5,l5⟩ := stable 5 right hf5 hl5
  exact .inr ⟨f,l,left,right,f0,f1,f4,f5,l0,l1,l4,l5,move.markov.trans normalize⟩

/-- Signs for one increasing pass in a seven-strand candidate. -/
def passProfile (left right two three : Sign) (i : Fin 6) : Sign :=
  if i = 0 then left else if i = 1 then left.flip else if i = 2 then two else
    if i = 3 then three else if i = 4 then right.flip else right

/-- An increasing two-pass word with opposite homogeneous signs in
both boundary pairs. -/
def sevenStrandProfile (left right firstTwo firstThree lastTwo lastThree : Sign) : Braid :=
  twoPassBraid (List.finRange 6) (passProfile left right firstTwo firstThree)
    (passProfile left right lastTwo lastThree)

private def signs : List Sign := [.positive,.negative]

private theorem mem_signs (s : Sign) : s ∈ signs := by
  cases s <;> simp [signs]

/-- All signed representatives still needed for the doubled
seven-strand family. -/
def sevenStrandProfiles : List Braid :=
  signs.flatMap fun left => signs.flatMap fun right =>
    signs.flatMap fun a => signs.flatMap fun b =>
      signs.flatMap fun c => signs.map (sevenStrandProfile left right a b c)

theorem sevenStrandProfiles_length : sevenStrandProfiles.length = 64 := by decide +kernel

private theorem eq_passProfile (f : Signs) (left right : Sign)
    (h0 : f 0 = left) (h1 : f 1 = left.flip) (h4 : f 4 = right.flip) (h5 : f 5 = right) :
    f = passProfile left right (f 2) (f 3) := by
  funext i
  have bound := i.isLt
  have six : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases six with hi | hi | hi | hi | hi | hi
  · rw [show i = 0 from Fin.ext hi]
    simpa [passProfile] using h0
  · rw [show i = 1 from Fin.ext hi]
    simpa [passProfile] using h1
  · rw [show i = 2 from Fin.ext hi]
    simp [passProfile]
  · rw [show i = 3 from Fin.ext hi]
    simp [passProfile]
  · rw [show i = 4 from Fin.ext hi]
    simpa [passProfile] using h4
  · rw [show i = 5 from Fin.ext hi]
    simpa [passProfile] using h5

/-- A doubled seven-strand unit-Jones knot can be narrowed with its
excess unchanged or is Markov equivalent to a listed representative. -/
theorem seven_strand_profile_cover (w : BraidWord 6) (knot : IsKnot ⟨6,w⟩)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 6, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small) ∨
    ∃ b ∈ sevenStrandProfiles, MarkovEquivalent ⟨6,w⟩ b := by
  rcases seven_strand_increasing_pass_reduction w knot unit double with move |
    ⟨first,last,left,right,hf0,hf1,hf4,hf5,hl0,hl1,hl4,hl5,move⟩
  · exact .inl move
  refine .inr ⟨sevenStrandProfile left right (first 2) (first 3) (last 2) (last 3),?_,?_⟩
  · simp only [sevenStrandProfiles,List.mem_flatMap]
    exact ⟨left,mem_signs left,right,mem_signs right,first 2,mem_signs _,first 3,mem_signs _,
      last 2,mem_signs _,List.mem_map_of_mem (mem_signs (last 3))⟩
  · rwa [eq_passProfile first left right hf0 hf1 hf4 hf5,
      eq_passProfile last left right hl0 hl1 hl4 hl5] at move

end Jones.AdjacentProjection
