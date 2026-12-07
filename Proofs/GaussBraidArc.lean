import Proofs.GaussBraidStrand

/-! Continuity of a consecutive passage between two crossings, both
within the braid and through the closure join. -/

namespace Jones.GaussReidemeister

open ClosurePermutation CyclicAdjacency

abbrev LabeledRows (n : Nat) := List (Crossing n × Nat)

private def between (front : LabeledRows n) (left : Crossing n × Nat) (x : Nat) : Nat :=
  swap left.1.index.val (followRows front x)

private theorem followRows_through (front middle : LabeledRows n) (left : Crossing n × Nat) (x : Nat) :
    followRows (front ++ left::middle) x = followRows middle (between front left x) := by
  rw [followRows_append]
  rfl

private theorem linear_visits_split {front middle back : LabeledRows n} {left right : Crossing n × Nat}
    {x : Nat} {a b : Event} (labelA : a.crossing = left.2) (labelB : b.crossing = right.2)
    (unique : ((front ++ left::(middle ++ right::back)).map Prod.snd).Nodup)
    (memA : a ∈ strandVisits (front ++ left::(middle ++ right::back)) x)
    (memB : b ∈ strandVisits (front ++ left::(middle ++ right::back)) x) :
    let y := between front left x
    visitAt right (followRows middle y) = [b] ∧
    strandVisits (front ++ left::(middle ++ right::back)) x =
      strandVisits front x ++ a :: (strandVisits middle y ++ b ::
        strandVisits back (swap right.1.index.val (followRows middle y))) := by
  dsimp only
  have ⟨beforeA,afterA⟩ := marked_label_outside front (middle ++ right::back) left unique
  have first := visit_at_marked front (middle ++ right::back) left x a labelA beforeA afterA memA
  have cut : (front ++ left::middle) ++ right::back = front ++ left::(middle ++ right::back) := by
    simp [List.append_assoc]
  have ⟨beforeB,afterB⟩ := marked_label_outside (front ++ left::middle) back right (cut ▸ unique)
  have last := visit_at_marked (front ++ left::middle) back right x b labelB beforeB afterB (cut ▸ memB)
  rw [followRows_through] at last
  refine ⟨last,?_⟩
  rw [strandVisits_append,strandVisits,first]
  change strandVisits front x ++ ([a] ++ strandVisits (middle ++ right::back) (between front left x)) = _
  rw [strandVisits_append,strandVisits,last]
  simp

/-- A strand passage between two marked crossings, on one unchanged column. -/
structure ClearArc {n : Nat} (left right : Crossing n × Nat) (middle : LabeledRows n) (a b : Event) where
  column : Nat
  leaves : visitAt left (swap left.1.index.val column) = [a]
  enters : visitAt right column = [b]
  clear : ∀ row ∈ middle, ¬ touchesColumn row.1 column

theorem clearArc_ordered {front middle back : LabeledRows n} {left right : Crossing n × Nat}
    {a b : Event} (labelA : a.crossing = left.2) (labelB : b.crossing = right.2)
    (unique : ((front ++ left::(middle ++ right::back)).map Prod.snd).Nodup)
    (pair : (∃ x, (a,b) ∈ linearPairs (strandVisits (front ++ left::(middle ++ right::back)) x)) ∨
      ∃ x, (strandVisits (front ++ left::(middle ++ right::back)) x).getLast? = some a ∧
        (strandVisits (front ++ left::(middle ++ right::back))
          (followRows (front ++ left::(middle ++ right::back)) x)).head? = some b) :
    Nonempty (ClearArc left right middle a b) := by
  rcases pair with ⟨x,localPair⟩ | ⟨x,last,first⟩
  · have ⟨memA,memB⟩ := linearPairs_mem localPair
    have ⟨arrives,split⟩ := linear_visits_split labelA labelB unique memA memB
    have labels := (strandVisits_labels (front ++ left::(middle ++ right::back)) x).nodup unique
    rw [split] at localPair labels
    have empty := linearPairs_marked labels localPair
    have stationary := followRows_of_no_visits middle (between front left x) empty
    rw [stationary] at arrives
    have ⟨beforeA,afterA⟩ := marked_label_outside front (middle ++ right::back) left unique
    have leaves := visit_at_marked front (middle ++ right::back) left x a labelA beforeA afterA memA
    refine ⟨⟨between front left x,?_,arrives,untouched_of_no_visits middle _ empty⟩⟩
    simpa only [between,swap_involutive] using leaves
  · have ⟨_,afterA⟩ := marked_label_outside front (middle ++ right::back) left unique
    have cutA : (front ++ [left]) ++ (middle ++ right::back) =
        front ++ left::(middle ++ right::back) := by simp
    rw [← cutA] at last
    have untouched := after_last_visit_untouched (front ++ [left]) (middle ++ right::back) x a (labelA ▸ afterA) last
    rw [cutA] at untouched
    have cutB : (front ++ left::middle) ++ right::back = front ++ left::(middle ++ right::back) := by
      simp [List.append_assoc]
    rw [← cutB] at first
    have ⟨beforeB,afterB⟩ := marked_label_outside (front ++ left::middle) back right (cutB ▸ unique)
    have ⟨arrives,_⟩ := first_visit_at (front ++ left::middle) back right _ b labelB beforeB afterB first
    rw [cutB] at arrives
    exact False.elim (untouched right (by simp) (touches_of_visit arrives))

theorem clearArc_wrapped {front middle back : LabeledRows n} {left right : Crossing n × Nat}
    {a b : Event} (labelA : a.crossing = left.2) (labelB : b.crossing = right.2)
    (unique : ((front ++ right::(middle ++ left::back)).map Prod.snd).Nodup)
    (pair : (∃ x, (a,b) ∈ linearPairs (strandVisits (front ++ right::(middle ++ left::back)) x)) ∨
      ∃ x, (strandVisits (front ++ right::(middle ++ left::back)) x).getLast? = some a ∧
        (strandVisits (front ++ right::(middle ++ left::back))
          (followRows (front ++ right::(middle ++ left::back)) x)).head? = some b) :
    Nonempty (ClearArc left right (back ++ front) a b) := by
  rcases pair with ⟨x,localPair⟩ | ⟨x,last,first⟩
  · have ⟨memA,memB⟩ := linearPairs_mem localPair
    have ⟨_,split⟩ := linear_visits_split labelB labelA unique memB memA
    have labels := (strandVisits_labels (front ++ right::(middle ++ left::back)) x).nodup unique
    rw [split] at localPair labels
    exact False.elim (linearPairs_marked_reverse labels localPair)
  · have cutA : (front ++ right::middle) ++ left::back = front ++ right::(middle ++ left::back) := by
      simp [List.append_assoc]
    rw [← cutA] at last
    have ⟨beforeA,afterA⟩ := marked_label_outside (front ++ right::middle) back left (cutA ▸ unique)
    have leaves := last_visit_at (front ++ right::middle) back left x a labelA beforeA afterA last
    rw [cutA] at leaves
    rw [show (front ++ right::middle) ++ left::back =
      ((front ++ right::middle) ++ [left]) ++ back by simp] at last
    have suffix := after_last_visit_untouched ((front ++ right::middle) ++ [left]) back x a (labelA ▸ afterA) last
    rw [show ((front ++ right::middle) ++ [left]) ++ back =
      front ++ right::(middle ++ left::back) by simp [List.append_assoc]] at suffix
    have ⟨beforeB,afterB⟩ := marked_label_outside front (middle ++ left::back) right unique
    have ⟨arrives,untouchedFront⟩ := first_visit_at front (middle ++ left::back) right _ b labelB beforeB afterB first
    refine ⟨⟨_,leaves,arrives,?_⟩⟩
    intro row included
    exact (List.mem_append.mp included).elim (suffix row) (untouchedFront row)

/-- Entering and leaving at opposite visits of a shared crossing uses
the same column. -/
theorem ClearArc.meetingColumn {left right next : Crossing n × Nat}
    {middle outer : LabeledRows n} {a b u v : Event}
    (forward : ClearArc left right middle a b) (reverse : ClearArc next left outer u v)
    (different : a.over ≠ v.over) : forward.column = reverse.column := by
  have distinct : swap left.1.index.val forward.column ≠ reverse.column := by
    intro same
    have events := forward.leaves.symm.trans (same ▸ reverse.enters)
    exact different (congrArg Event.over (List.singleton_inj.mp events))
  have fromLeft := swap_touches.mp (touches_of_visit forward.leaves)
  have toLeft := touches_of_visit reverse.enters
  rcases fromLeft with pos | pos
  · have swapped : swap left.1.index.val forward.column = left.1.index.val+1 := by simp [swap,pos]
    simp only [swapped] at distinct
    rcases toLeft with same | different
    · exact pos.trans same.symm
    · exact False.elim (distinct different.symm)
  · have swapped : swap left.1.index.val forward.column = left.1.index.val := by simp [swap,pos]
    simp only [swapped] at distinct
    rcases toLeft with different | same
    · exact False.elim (distinct different.symm)
    · exact pos.trans same.symm

/-- Split the rows at two distinct marked crossings in their word order. -/
theorem labeledRows_pair_order {rows : LabeledRows n} {left right : Crossing n × Nat}
    (atLeft : left ∈ rows) (atRight : right ∈ rows) (distinct : left ≠ right) :
    (∃ front middle back, rows = front ++ left::(middle ++ right::back)) ∨
    (∃ front middle back, rows = front ++ right::(middle ++ left::back)) := by
  obtain ⟨front,tail,rfl⟩ := List.append_of_mem atLeft
  rcases List.mem_append.mp atRight with before | later
  · obtain ⟨pre,mid,rfl⟩ := List.append_of_mem before
    exact Or.inr ⟨pre,mid,tail,by simp [List.append_assoc]⟩
  · rcases List.mem_cons.mp later with same | after
    · exact False.elim (distinct same.symm)
    · obtain ⟨mid,back,rfl⟩ := List.append_of_mem after
      exact Or.inl ⟨front,mid,back,rfl⟩

theorem braidCode_visit_row {b : Braid} {labels : List Nat} {code : Code} {e : Event}
    (read : braidCode b labels = some code) (member : e ∈ code) :
    ∃ row ∈ b.word.zip labels, e.crossing = row.2 ∧ e.positive = (row.1.sign == .positive) := by
  obtain ⟨row,inRows,atRow⟩ := List.mem_flatMap.mp ((braidCode_perm_crossingVisits read).mem_iff.mp member)
  exact ⟨row,inRows,crossingVisits_label row atRow,crossingVisits_sign row atRow⟩

end Jones.GaussReidemeister
