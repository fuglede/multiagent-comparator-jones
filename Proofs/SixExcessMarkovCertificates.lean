import Proofs.SixExcessMarkovCertificateData
import Proofs.NineCrossingDetection
import Proofs.LeftDestabilization

/-!
# Replay of signed six-excess reductions
-/

namespace Jones.SixExcessMarkov

open BraidReduction

private def decode (n : Nat) (order : List Nat) (mask : Nat) : BraidWord (n+1) :=
  order.zipIdx.map fun (i,p) =>
    ⟨⟨i % (n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩, if mask.testBit p then .negative else .positive⟩

private def signedWord (n : Nat) (word : List Int) : BraidWord (n+1) :=
  word.map fun i =>
    ⟨⟨(i.natAbs-1) % (n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩, if i < 0 then .negative else .positive⟩

private def target (w : BraidWord n) : Bool :=
  decide (w.length ≤ 9) ||
    (decide (w.length ≤ n+6) && (List.finRange n).any fun i => (w.map Crossing.index).count i == 1)

private def rowWords (n : Nat) (entry : Entry) : List (BraidWord (n+1)) :=
  entry.2.map fun (mask,_) => decode n entry.1 mask

private def tableWords (n : Nat) (batches : List (List Entry)) : List (BraidWord (n+1)) :=
  batches.flatten.flatMap (rowWords n)

private def checkEntry (n : Nat) (recipes : List (List (Edit (n+1)))) (entry : Entry) : Bool :=
  entry.2.all fun (mask,index) =>
    recipes[index]?.any fun recipe => checkTo (decode n entry.1 mask) target recipe

private theorem table_sound (n : Nat) (recipes : List (List (Edit (n+1))))
    (batches : List (List Entry))
    (checked : ∀ batch ∈ batches, batch.all (checkEntry n recipes) = true)
    {w : BraidWord (n+1)} (member : w ∈ tableWords n batches) :
    ∃ v : BraidWord (n+1), MarkovEquivalent ⟨n+1,w⟩ ⟨n+1,v⟩ ∧ target v = true := by
  obtain ⟨entry,inTable,inRow⟩ := List.mem_flatMap.mp member
  obtain ⟨batch,known,within⟩ := List.mem_flatten.mp inTable
  obtain ⟨⟨mask,index⟩,listed,eq⟩ := List.mem_map.mp inRow
  have accepted := List.all_eq_true.mp (checked batch known) entry within
  have path := List.all_eq_true.mp accepted (mask,index) listed
  cases h : recipes[index]? with
  | none => simp [h] at path
  | some edits =>
    have ok : checkTo w target edits = true := by simpa [h,eq] using path
    exact checkTo_sound ok

private theorem four_checked :
    ∀ batch ∈ batches4, batch.all (checkEntry 3 recipes4) = true := by
  intro batch h
  simp only [batches4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem five_checked :
    ∀ batch ∈ batches5, batch.all (checkEntry 4 recipes5) = true := by
  intro batch h
  simp only [batches5,List.mem_cons,List.not_mem_nil,or_false] at h
  subst batch
  decide +kernel

private theorem target_sound {n : Nat} {w v : BraidWord (n+1)}
    (move : MarkovEquivalent ⟨n+1,w⟩ ⟨n+1,v⟩) (reached : target v = true)
    (knot : IsKnot ⟨n+1,w⟩) (unit : jonesCoefficient ⟨n+1,w⟩ = oneCoefficient) :
    IsUnknot ⟨n+1,w⟩ ∨
      ∃ small : Braid, MarkovEquivalent ⟨n+1,w⟩ small ∧
        small.gaps = n ∧ small.word.length ≤ n+6 ∧
        IsKnot small ∧ jonesCoefficient small = oneCoefficient := by
  have knot' := SingletonCut.isKnot_of_markov move knot
  have unit' := (jonesCoefficient_markov move).symm.trans unit
  simp only [target,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at reached
  rcases reached with short | ⟨size,once⟩
  · exact .inl (move.trans (detectsUnknot_of_word_length_le_nine ⟨n+1,v⟩ knot' unit' short))
  · obtain ⟨i,_,singleton⟩ := List.any_eq_true.mp once
    obtain ⟨small,gaps,letters,collapse⟩ :=
      SingletonCut.collapse_singleton_at ⟨n+1,v⟩ i (beq_iff_eq.mp singleton)
    change small.gaps+1 = n+1 at gaps
    change small.word.length+1 = v.length at letters
    exact .inr ⟨small,move.trans collapse,by omega,by omega,
      SingletonCut.isKnot_of_markov collapse knot', (jonesCoefficient_markov collapse).symm.trans unit'⟩

/-- The recorded five-strand words with verified shortening recipes. -/
def recordedFour : List (BraidWord 4) := tableWords 3 batches4

/-- Every recorded five-strand unit-Jones knot is an unknot. -/
theorem detects_recorded_four {w : BraidWord 4} (member : w ∈ recordedFour)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  obtain ⟨v,move,reached⟩ := table_sound 3 recipes4 batches4 four_checked member
  rcases target_sound move reached knot unit with solved | ⟨small,reduce,_,short,smallKnot,smallUnit⟩
  · exact solved
  · exact reduce.trans (detectsUnknot_of_word_length_le_nine small smallKnot smallUnit short)

private theorem remove_middle_right (front back : BraidWord n) (s : Sign) :
    MarkovEquivalent ⟨n+1,front.map Crossing.widen ++ ⟨Fin.last n,s⟩ :: back.map Crossing.widen⟩
      ⟨n,back ++ front⟩ := by
  have cycle := MarkovEquivalent.step
    (.cycle (front.map Crossing.widen ++ [⟨Fin.last n,s⟩]) (back.map Crossing.widen))
  have rotation : MarkovEquivalent
      ⟨n+1,front.map Crossing.widen ++ ⟨Fin.last n,s⟩ :: back.map Crossing.widen⟩
      ⟨n+1,(back ++ front).map Crossing.widen ++ [⟨Fin.last n,s⟩]⟩ := by
    simpa only [List.map_append,List.append_assoc,List.cons_append,List.nil_append] using cycle
  exact rotation.trans (.symm (.step (.stabilize (back ++ front) s)))

private theorem remove_middle_left (front back : BraidWord n) (s : Sign) :
    MarkovEquivalent ⟨n+1,front.map LeftDestabilization.shiftCrossing ++
      ⟨0,s⟩ :: back.map LeftDestabilization.shiftCrossing⟩ ⟨n,back ++ front⟩ := by
  have cycle := MarkovEquivalent.step
    (.cycle (front.map LeftDestabilization.shiftCrossing ++ [⟨0,s⟩])
      (back.map LeftDestabilization.shiftCrossing))
  have rotation : MarkovEquivalent ⟨n+1,front.map LeftDestabilization.shiftCrossing ++
      ⟨0,s⟩ :: back.map LeftDestabilization.shiftCrossing⟩
      ⟨n+1,(back ++ front).map LeftDestabilization.shiftCrossing ++ [⟨0,s⟩]⟩ := by
    simpa only [List.map_append,List.append_assoc,List.cons_append,List.nil_append] using cycle
  exact rotation.trans (LeftDestabilization.left_stabilization (back ++ front) s)

private theorem detects_after_narrowing {w : BraidWord 5} {narrow : BraidWord 4}
    (move : MarkovEquivalent ⟨5,w⟩ ⟨4,narrow⟩)
    {edits : List (Edit 4)} (finished : checkTo narrow target edits = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  obtain ⟨v,replay,reached⟩ := checkTo_sound finished
  have knot' := SingletonCut.isKnot_of_markov move knot
  have unit' := (jonesCoefficient_markov move).symm.trans unit
  rcases target_sound replay reached knot' unit' with solved | ⟨small,reduce,_,short,smallKnot,smallUnit⟩
  · exact move.trans solved
  · exact move.trans (reduce.trans (detectsUnknot_of_word_length_le_nine small smallKnot smallUnit short))

private def exceptionalRight : BraidWord 5 := signedWord 4 [1, 1, -2, 1, 3, -2, 4, -3, -5, 4, -5]

private theorem exceptionalRight_detects (knot : IsKnot ⟨5,exceptionalRight⟩)
    (unit : jonesCoefficient ⟨5,exceptionalRight⟩ = oneCoefficient) : IsUnknot ⟨5,exceptionalRight⟩ := by
  let front := signedWord 3 [-4]
  let back := signedWord 3 [4, 1, 3, -2, -3, -4, 1, 1, -2, 3, -4]
  have expose : MarkovEquivalent ⟨5,exceptionalRight⟩
      ⟨5,front.map Crossing.widen ++ ⟨Fin.last 4,.positive⟩ :: back.map Crossing.widen⟩ :=
    check_sound (edits := [.cycle 4,.insert 3 .negative,.cycle 1,.braid 0 0 1,.cycle 6,.braid 0 0 4,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 2,.braid 0 1 4,.cycle 1,.braid 0 0 4]) (by decide +kernel)
  exact detects_after_narrowing (expose.trans (remove_middle_right front back .positive))
    (edits := [.cycle 11,.cancel 0 0,.cycle 1,.braid 0 0 0,.cycle 8,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1]) (by decide +kernel) knot unit

private def exceptionalLeft : BraidWord 5 := signedWord 4 [1, -2, 1, 3, -2, 4, -3, -5, 4, -5, -5]

private theorem exceptionalLeft_detects (knot : IsKnot ⟨5,exceptionalLeft⟩)
    (unit : jonesCoefficient ⟨5,exceptionalLeft⟩ = oneCoefficient) : IsUnknot ⟨5,exceptionalLeft⟩ := by
  let front := signedWord 3 [1]
  let back := signedWord 3 [-1, -2, -4, 3, -4, -4, 2, 1, 3, -2, 1]
  have expose : MarkovEquivalent ⟨5,exceptionalLeft⟩
      ⟨5,front.map LeftDestabilization.shiftCrossing ++ ⟨0,.negative⟩ :: back.map LeftDestabilization.shiftCrossing⟩ :=
    check_sound (edits := [.cycle 4,.insert 0 .positive,.cycle 1,.braid 0 0 6,.cycle 2,.exposeCycle 1,.braid 0 0 4,.cycle 11,.exposeCycle 1,.exposeCycle 1,.braid 0 0 5,.cycle 1,.braid 0 0 6]) (by decide +kernel)
  exact detects_after_narrowing (expose.trans (remove_middle_left front back .negative))
    (edits := [.cycle 11,.cancel 0 0,.exposeCycle 1,.braid 0 0 2,.cycle 8,.exposeCycle 1,.exposeCycle 1,.braid 0 0 3]) (by decide +kernel) knot unit

/-- The recorded six-strand words, including the two recipes that
remove an outer singleton before the final cancellation. -/
def recordedFive : List (BraidWord 5) := exceptionalRight :: exceptionalLeft :: tableWords 4 batches5

theorem recordedFour_length : recordedFour.length = 610 := by decide +kernel
theorem recordedFive_length : recordedFive.length = 44 := by decide +kernel

/-- A recorded six-strand unit-Jones knot is an unknot or reaches a
five-strand word of at most ten crossings. -/
theorem reduces_recorded_five {w : BraidWord 5} (member : w ∈ recordedFive)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) :
    IsUnknot ⟨5,w⟩ ∨ ∃ v : BraidWord 4, MarkovEquivalent ⟨5,w⟩ ⟨4,v⟩ ∧
      v.length ≤ 10 ∧ IsKnot ⟨4,v⟩ ∧ jonesCoefficient ⟨4,v⟩ = oneCoefficient := by
  simp only [recordedFive,List.mem_cons] at member
  rcases member with rfl | rfl | listed
  · exact .inl (exceptionalRight_detects knot unit)
  · exact .inl (exceptionalLeft_detects knot unit)
  obtain ⟨v,move,reached⟩ := table_sound 4 recipes5 batches5 five_checked listed
  rcases target_sound move reached knot unit with solved | ⟨⟨n,short⟩,reduce,gaps,shorter,smallKnot,smallUnit⟩
  · exact .inl solved
  · change n = 4 at gaps
    subst n
    exact .inr ⟨short,reduce,shorter,smallKnot,smallUnit⟩

end Jones.SixExcessMarkov
