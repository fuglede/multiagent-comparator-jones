import Proofs.GaussBraidMoveReplay
import Proofs.GaussBraidStrand
import Proofs.BraidWindowReplay

/-! Replay a planar bigon by exposing and cancelling the corresponding
crossings in a cyclic rotation of the braid word. -/

namespace Jones.GaussReidemeister

open ClosurePermutation CyclicAdjacency

private abbrev Rows (n : Nat) := List (Crossing n × Nat)

private def between (front : Rows n) (left : Crossing n × Nat) (x : Nat) : Nat :=
  swap left.1.index.val (followRows front x)

private theorem followRows_through (front middle : Rows n) (left : Crossing n × Nat) (x : Nat) :
    followRows (front ++ left::middle) x = followRows middle (between front left x) := by
  rw [followRows_append]
  rfl

private theorem linear_visits_split {front middle back : Rows n} {left right : Crossing n × Nat}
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

private structure ClearArc {n : Nat} (left right : Crossing n × Nat) (middle : Rows n) (b : Event) where
  column : Nat
  leaves : touchesColumn left.1 column
  enters : visitAt right column = [b]
  clear : ∀ row ∈ middle, ¬ touchesColumn row.1 column

private theorem clearArc_ordered {front middle back : Rows n} {left right : Crossing n × Nat}
    {a b : Event} (labelA : a.crossing = left.2) (labelB : b.crossing = right.2)
    (unique : ((front ++ left::(middle ++ right::back)).map Prod.snd).Nodup)
    (pair : (∃ x, (a,b) ∈ linearPairs (strandVisits (front ++ left::(middle ++ right::back)) x)) ∨
      ∃ x, (strandVisits (front ++ left::(middle ++ right::back)) x).getLast? = some a ∧
        (strandVisits (front ++ left::(middle ++ right::back))
          (followRows (front ++ left::(middle ++ right::back)) x)).head? = some b) :
    Nonempty (ClearArc left right middle b) := by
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
    exact ⟨⟨between front left x,swap_touches.mpr (touches_of_visit leaves),arrives,
      untouched_of_no_visits middle _ empty⟩⟩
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

private theorem clearArc_wrapped {front middle back : Rows n} {left right : Crossing n × Nat}
    {a b : Event} (labelA : a.crossing = left.2) (labelB : b.crossing = right.2)
    (unique : ((front ++ right::(middle ++ left::back)).map Prod.snd).Nodup)
    (pair : (∃ x, (a,b) ∈ linearPairs (strandVisits (front ++ right::(middle ++ left::back)) x)) ∨
      ∃ x, (strandVisits (front ++ right::(middle ++ left::back)) x).getLast? = some a ∧
        (strandVisits (front ++ right::(middle ++ left::back))
          (followRows (front ++ right::(middle ++ left::back)) x)).head? = some b) :
    Nonempty (ClearArc left right (back ++ front) b) := by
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

private theorem same_gap_and_distant {left right : Crossing n × Nat} {middle : Rows n}
    {b v : Event} (different : b.over ≠ v.over)
    (over : ClearArc left right middle b) (under : ClearArc left right middle v) :
    right.1.index = left.1.index ∧
    ∀ c ∈ middle.map Prod.fst, left.1.index.val+1 < c.index.val ∨ c.index.val+1 < left.1.index.val := by
  have distinct : over.column ≠ under.column := by
    intro same
    have e := over.enters.symm.trans (same ▸ under.enters)
    exact different (congrArg Event.over (List.singleton_inj.mp e))
  have leftOver := over.leaves
  have leftUnder := under.leaves
  have rightOver := touches_of_visit over.enters
  have rightUnder := touches_of_visit under.enters
  simp only [touchesColumn] at leftOver leftUnder rightOver rightUnder
  refine ⟨Fin.ext (by omega),?_⟩
  intro c mem
  obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp mem
  have noOver := over.clear row inRows
  have noUnder := under.clear row inRows
  simp only [touchesColumn,not_or] at noOver noUnder
  omega

private theorem braidCode_visit_row {b : Braid} {labels : List Nat} {code : Code} {e : Event}
    (read : braidCode b labels = some code) (member : e ∈ code) :
    ∃ row ∈ b.word.zip labels, e.crossing = row.2 ∧ e.positive = (row.1.sign == .positive) := by
  obtain ⟨row,inRows,atRow⟩ := List.mem_flatMap.mp ((braidCode_perm_crossingVisits read).mem_iff.mp member)
  exact ⟨row,inRows,crossingVisits_label row atRow,crossingVisits_sign row atRow⟩

private theorem rows_order {rows : Rows n} {left right : Crossing n × Nat}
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

private theorem cancel_parallel {left right : Crossing n × Nat} {middle : Rows n} {b v : Event}
    (opposite : (left.1.sign == .positive) ≠ (right.1.sign == .positive))
    (different : b.over ≠ v.over)
    (over : ClearArc left right middle b) (under : ClearArc left right middle v)
    (front back : Rows n) :
    MarkovEquivalent ⟨n,(front ++ left::(middle ++ right::back)).map Prod.fst⟩
      ⟨n,(front ++ middle ++ back).map Prod.fst⟩ := by
  have ⟨same,far⟩ := same_gap_and_distant different over under
  have flipped : right.1.sign = left.1.sign.flip := by
    cases first : left.1.sign <;> cases second : right.1.sign <;>
      simp [first,second,Sign.flip] at opposite ⊢
  have inverse : right.1 = ⟨left.1.index,left.1.sign.flip⟩ := by
    cases eq : right.1 with
    | mk index sign =>
      have indexEq := (congrArg Crossing.index eq.symm).trans same
      have signEq := (congrArg Crossing.sign eq.symm).trans flipped
      exact Crossing.mk.injEq .. |>.mpr ⟨indexEq,signEq⟩
  have move := ((BraidWindowReplay.cancelDistant left.1 (middle.map Prod.fst) far).context
    (front.map Prod.fst) (back.map Prod.fst)).markov
  simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,inverse] using move

/-- Check for consecutive underpasses from the first label to the second. -/
def bigonSameDirection (code : Code) (c d : Nat) : Bool :=
  (cyclicPairs code).any fun (u,v) => u.crossing == c && v.crossing == d && !u.over && !v.over

/-- A parallel bigon in the Gauss code of a braid closure gives a Markov
equivalence that cancels two crossings at the same width. -/
theorem braidCode_parallel_bigon_markov_reduce {source : Braid} {labels : List Nat}
    {code edited : Code} {c d : Nat} (read : braidCode source labels = some code)
    (bigon : (Move.bigon c d).apply code = some edited)
    (parallel : bigonSameDirection code c d = true) :
    ∃ target : Braid, target.gaps = source.gaps ∧ target.word.length+2 = source.word.length ∧
      MarkovEquivalent source target := by
  obtain ⟨n,word⟩ := source
  let rows := word.zip labels
  have ⟨length,distinct,_⟩ := (braidCode_isSome_iff ⟨n,word⟩ labels).mp (by simp [read])
  have listed : rows.map Prod.fst = word := List.map_fst_zip (Nat.le_of_eq length)
  have unique : (rows.map Prod.snd).Nodup := by
    rw [List.map_snd_zip (Nat.le_of_eq length.symm)]
    exact distinct
  obtain ⟨different,a,b,overPair,cA,dB,_,overB,sign⟩ := bigon_over_visits bigon
  obtain ⟨⟨u,v⟩,underPair,under⟩ := List.any_eq_true.mp parallel
  simp only [Bool.and_eq_true,beq_iff_eq] at under
  obtain ⟨left,atLeft,aLabel,aSign⟩ := braidCode_visit_row read (List.of_mem_zip overPair).1
  have inCode : b ∈ code := (List.mem_append.mp (List.of_mem_zip overPair).2).elim
    List.mem_of_mem_drop List.mem_of_mem_take
  obtain ⟨right,atRight,bLabel,bSign⟩ := braidCode_visit_row read inCode
  have wide : 0 < n := Nat.zero_lt_of_lt left.1.index.isLt
  have opposite : (left.1.sign == .positive) ≠ (right.1.sign == .positive) := by rwa [aSign,bSign] at sign
  have underV : v.over = false := by cases h : v.over <;> simp_all
  have differentOver : b.over ≠ v.over := by simp [overB,underV]
  have uLabel : u.crossing = left.2 := under.1.1.1.trans (cA.symm.trans aLabel)
  have vLabel : v.crossing = right.2 := under.1.1.2.trans (dB.symm.trans bLabel)
  have differentRows : left ≠ right := fun same =>
    different (cA.symm.trans (aLabel.trans ((congrArg Prod.snd same).trans (bLabel.symm.trans dB))))
  have overArc := braidCode_adjacent_cases read wide overPair
  have underArc := braidCode_adjacent_cases read wide underPair
  change (∃ x, (a,b) ∈ linearPairs (strandVisits rows x)) ∨
    ∃ x, (strandVisits rows x).getLast? = some a ∧
    (strandVisits rows (followRows rows x)).head? = some b at overArc
  change (∃ x, (u,v) ∈ linearPairs (strandVisits rows x)) ∨
    ∃ x, (strandVisits rows x).getLast? = some u ∧
    (strandVisits rows (followRows rows x)).head? = some v at underArc
  rcases rows_order (rows := rows) atLeft atRight differentRows with ⟨front,middle,back,ordered⟩ | ⟨front,middle,back,wrapped⟩
  · simp only [ordered] at overArc underArc unique
    obtain ⟨acrossOver⟩ := clearArc_ordered aLabel bLabel unique overArc
    obtain ⟨acrossUnder⟩ := clearArc_ordered uLabel vLabel unique underArc
    have move := cancel_parallel opposite differentOver acrossOver acrossUnder front back
    rw [← ordered,listed] at move
    refine ⟨⟨n,(front ++ middle ++ back).map Prod.fst⟩,rfl,?_,move⟩
    change ((front ++ middle ++ back).map Prod.fst).length+2 = word.length
    rw [← listed,ordered]
    simp
    omega
  · simp only [wrapped] at overArc underArc unique
    obtain ⟨acrossOver⟩ := clearArc_wrapped aLabel bLabel unique overArc
    obtain ⟨acrossUnder⟩ := clearArc_wrapped uLabel vLabel unique underArc
    have changed := cancel_parallel opposite differentOver acrossOver acrossUnder [] middle
    have rotation : MarkovEquivalent ⟨n,word⟩
        ⟨n,([] ++ left::((back ++ front) ++ right::middle)).map Prod.fst⟩ := by
      have move := MarkovStep.cycle ((front ++ right::middle).map Prod.fst) ((left::back).map Prod.fst)
      apply MarkovEquivalent.step
      simpa only [← List.map_append,List.append_assoc,List.cons_append,List.nil_append,← wrapped,listed] using move
    refine ⟨⟨n,([] ++ (back ++ front) ++ middle).map Prod.fst⟩,rfl,?_,rotation.trans changed⟩
    change (([] ++ (back ++ front) ++ middle).map Prod.fst).length+2 = word.length
    rw [← listed,wrapped]
    simp
    omega

private def replayBigonFrom (source : Braid) (labels : List Nat) (c d start other : Nat)
    (before : { g // braidCode source labels = some g })
    (deleted : { g // (Move.bigon c d).apply before.val = some g }) :
    Option (BraidDiagramLift source labels (.bigon c d) 0 2) := do
  let offset := (other+labels.length-start)%labels.length
  let kept := (labels.drop start ++ labels.take start).drop 1 |>.eraseIdx (offset-1)
  let target ← BraidMarkovReplay.applyEdit source (.fixed source.gaps [.cycle start,.cancel 0 (offset-1)])
  BraidDiagramLift.checkEndpoint 0 2 before deleted kept target

/-- Try both cyclic cuts for a planar bigon. Compare the code after the
certified Artin cancellation with the code after the planar deletion. -/
def replayBraidBigon (source : Braid) (labels : List Nat) (c d : Nat) :
    Option (BraidDiagramLift source labels (.bigon c d) 0 2) := do
  let before ← (braidCode source labels).attach
  let deleted ← ((Move.bigon c d).apply before.val).attach
  let i ← labels.idxOf? c
  let j ← labels.idxOf? d
  replayBigonFrom source labels c d i j before deleted <|>
    replayBigonFrom source labels c d j i before deleted

end Jones.GaussReidemeister
