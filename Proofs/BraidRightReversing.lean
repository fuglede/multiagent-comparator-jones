import Proofs.SignedArtinMoves

/-! Bounded right reversing for Artin braid words. A successful test
comes with an Artin equivalence in the challenge's presentation. -/

namespace Jones.SignedArtin

private def positive (i : Fin n) : Crossing n := ⟨i,.positive⟩

private def negative (i : Fin n) : Crossing n := ⟨i,.negative⟩

private theorem reverse_adjacent (i j : Fin n)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    Equivalent [negative i,positive j] [positive j,positive i,negative j,negative i] := by
  have insert : Equivalent [negative i,positive j] [negative i,positive j,positive i,negative i] :=
    (Equivalent.step (.context [negative i,positive j] [] (.cancel i .positive))).symm
  exact insert.trans ((braid_signed_right j i .positive .negative adjacent.symm).symm.context [] [negative i])

private structure Reversed (source : BraidWord n) where
  target : BraidWord n
  sound : Equivalent source target

private def reversePair (i j : Fin n) : Reversed [negative i,positive j] :=
  if equal : i = j then
    ⟨[], equal ▸ Equivalent.step (.cancel i .negative)⟩
  else if adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val then
    ⟨_,reverse_adjacent i j adjacent⟩
  else
    ⟨_,commute_signed i j .negative .positive (by
      have different : i.val ≠ j.val := fun h => equal (Fin.ext h)
      omega)⟩

private def reverseTwo : (a b : Crossing n) → Option (Reversed [a,b])
  | ⟨i,.negative⟩,⟨j,.positive⟩ => some (reversePair i j)
  | ⟨i,.positive⟩,⟨j,.negative⟩ =>
    if equal : i = j then
      some ⟨[],equal ▸ Equivalent.step (.cancel i .positive)⟩
    else none
  | _,_ => none

private def reverseStep : (source : BraidWord n) → Option (Reversed source)
  | a :: b :: tail =>
    match reverseTwo a b with
    | some reversed => some ⟨reversed.target ++ tail,reversed.sound.context [] tail⟩
    | none => do
      let result ← reverseStep (b :: tail)
      return ⟨a :: result.target, by
        simpa only [List.append_nil,List.singleton_append] using result.sound.context [a] []⟩
  | _ => none

private def reverseBounded (source : BraidWord n) : Nat → Reversed source
  | 0 => ⟨source,.refl _⟩
  | fuel + 1 =>
    match reverseStep source with
    | none => ⟨source,.refl _⟩
    | some first =>
      let rest := reverseBounded first.target fuel
      ⟨rest.target,first.sound.trans rest.sound⟩

private def walkWord (front rest : BraidWord n) : Nat → BraidWord n
  | 0 => front.reverse ++ rest
  | fuel + 1 =>
    match rest with
    | a :: b :: tail =>
      match (reverseTwo a b).map Reversed.target with
      | none => walkWord (a :: front) (b :: tail) fuel
      | some edit =>
        match front with
        | [] => walkWord [] (edit ++ tail) fuel
        | c :: preceding => walkWord preceding (c :: (edit ++ tail)) fuel
    | _ => front.reverse ++ rest

private theorem walkWord_sound (front rest : BraidWord n) (fuel : Nat) :
    Equivalent (front.reverse ++ rest) (walkWord front rest fuel) := by
  induction fuel generalizing front rest with
  | zero => exact .refl _
  | succ fuel ih =>
    rcases rest with _ | ⟨a,u⟩
    · exact .refl _
    rcases u with _ | ⟨b,tail⟩
    · exact .refl _
    cases step : reverseTwo a b with
    | none =>
      simp only [walkWord,step,Option.map_none]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
        ih (a :: front) (b :: tail)
    | some edit =>
      simp only [walkWord,step,Option.map_some]
      have first := edit.sound.context front.reverse tail
      cases front with
      | nil => exact first.trans (ih [] (edit.target ++ tail))
      | cons c preceding =>
        have second : Equivalent ((c :: preceding).reverse ++ edit.target ++ tail)
            (walkWord preceding (c :: (edit.target ++ tail)) fuel) := by
          simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using
            ih preceding (c :: (edit.target ++ tail))
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using first.trans second

private theorem cancelCycle {front back : BraidWord n} (cancel : Equivalent (back ++ front) []) :
    Equivalent (front ++ back) [] := by
  have insert : Equivalent (front ++ back) (front ++ (back ++ front) ++ inverse front) := by
    simpa only [List.append_nil,List.append_assoc] using
      ((append_inverse_cancel front).context (front ++ back) []).symm
  have remove : Equivalent (front ++ (back ++ front) ++ inverse front) (front ++ inverse front) := by
    simpa only [List.append_nil] using cancel.context front (inverse front)
  exact insert.trans (remove.trans (append_inverse_cancel front))

private def reverseToEmpty (normalize : (word : BraidWord n) → Nat → Reversed word)
    (source : BraidWord n) (fuel : Nat) : Option (PLift (Equivalent source [])) :=
  let first := normalize source fuel
  if empty : first.target = [] then some ⟨empty ▸ first.sound⟩ else
    let cut := (first.target.takeWhile (fun c => c.sign == .positive)).length
    let front := first.target.take cut
    let back := first.target.drop cut
    let second := normalize (back ++ front) fuel
    if done : second.target = [] then
      let cycle := cancelCycle (front := front) (back := back) (done ▸ second.sound)
      some ⟨first.sound.trans (by simpa only [front,back,List.take_append_drop] using cycle)⟩
    else none

/-- Try to reverse the quotient of two braid words to the empty word.
A second pass compares the positive and negative blocks left by the first. -/
def rightReverseCheck (source target : BraidWord n) (fuel : Nat) : Bool :=
  (reverseToEmpty reverseBounded (inverse source ++ target) fuel).isSome

private theorem compare_sound {source target : BraidWord n}
    (cancel : Equivalent (inverse source ++ target) []) : Equivalent source target := by
  have first : Equivalent (source ++ (inverse source ++ target)) target := by
    simpa only [List.nil_append,List.append_assoc] using (append_inverse_cancel source).context [] target
  have second : Equivalent (source ++ (inverse source ++ target)) source := by
    simpa only [List.append_nil] using cancel.context source []
  exact second.symm.trans first

theorem rightReverseCheck_sound {source target : BraidWord n} {fuel : Nat}
    (checked : rightReverseCheck source target fuel = true) : Equivalent source target :=
  compare_sound (((reverseToEmpty reverseBounded (inverse source ++ target) fuel).get checked).down)

/-- Check an Artin equality by visiting each rewrite site with a list zipper.
The fuel counts both rewrites and positions visited. -/
def rightReverseWalkCheck (source target : BraidWord n) (fuel : Nat) : Bool :=
  let first := walkWord [] (inverse source ++ target) fuel
  if first.isEmpty then true else
    let cut := (first.takeWhile (fun c => c.sign == .positive)).length
    (walkWord [] (first.drop cut ++ first.take cut) fuel).isEmpty

theorem rightReverseWalkCheck_sound {source target : BraidWord n} {fuel : Nat}
    (checked : rightReverseWalkCheck source target fuel = true) : Equivalent source target := by
  apply compare_sound
  let first := walkWord [] (inverse source ++ target) fuel
  have move : Equivalent (inverse source ++ target) first := walkWord_sound [] (inverse source ++ target) fuel
  change (if first.isEmpty then true else
    let cut := (first.takeWhile (fun c => c.sign == .positive)).length
    (walkWord [] (first.drop cut ++ first.take cut) fuel).isEmpty) = true at checked
  by_cases empty : first.isEmpty = true
  · have eq := List.isEmpty_iff.mp empty
    exact eq ▸ move
  · simp only [empty] at checked
    let cut := (first.takeWhile (fun c => c.sign == .positive)).length
    have after : Equivalent (first.drop cut ++ first.take cut) [] :=
      (List.isEmpty_iff.mp checked) ▸ walkWord_sound [] (first.drop cut ++ first.take cut) fuel
    have cancel := cancelCycle (front := first.take cut) (back := first.drop cut) after
    rw [List.take_append_drop] at cancel
    exact move.trans cancel

/-- Check conjugacy by a supplied fixed-width braid word. -/
def conjugationCheck (source target bridge : BraidWord n) (fuel : Nat) : Bool :=
  rightReverseCheck (source ++ bridge) (bridge ++ target) fuel

theorem markov_of_intertwines {source target bridge : BraidWord n}
    (compare : Equivalent (source ++ bridge) (bridge ++ target)) :
    MarkovEquivalent ⟨n,source⟩ ⟨n,target⟩ := by
  have start : Equivalent (source ++ bridge ++ inverse bridge) source := by
    simpa only [List.append_nil,List.append_assoc] using (append_inverse_cancel bridge).context source []
  have finish : Equivalent (target ++ inverse bridge ++ bridge) target := by
    simpa only [List.append_nil,List.append_assoc] using (inverse_append_cancel bridge).context target []
  have middle : Equivalent (source ++ bridge ++ inverse bridge) (bridge ++ (target ++ inverse bridge)) := by
    simpa only [List.nil_append,List.append_assoc] using compare.context [] (inverse bridge)
  have cycle := MarkovEquivalent.step (.cycle bridge (target ++ inverse bridge))
  exact start.symm.markov.trans (middle.markov.trans (cycle.trans finish.markov))

theorem conjugationCheck_sound {source target bridge : BraidWord n} {fuel : Nat}
    (checked : conjugationCheck source target bridge fuel = true) :
    MarkovEquivalent ⟨n,source⟩ ⟨n,target⟩ :=
  markov_of_intertwines (rightReverseCheck_sound checked)

end Jones.SignedArtin
