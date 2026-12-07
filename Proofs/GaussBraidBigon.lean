import Proofs.GaussBraidMoveReplay
import Proofs.GaussBraidArc
import Proofs.BraidWindowReplay
import Proofs.GeneratorRepetition

/-! Replay a planar bigon by exposing and cancelling the corresponding
crossings in a cyclic rotation of the braid word. -/

namespace Jones.GaussReidemeister

open ClosurePermutation CyclicAdjacency

private theorem same_gap_and_distant {left right : Crossing n × Nat} {middle : LabeledRows n}
    {a b u v : Event} (different : b.over ≠ v.over)
    (over : ClearArc left right middle a b) (under : ClearArc left right middle u v) :
    right.1.index = left.1.index ∧
    ∀ c ∈ middle.map Prod.fst, left.1.index.val+1 < c.index.val ∨ c.index.val+1 < left.1.index.val := by
  have distinct : over.column ≠ under.column := by
    intro same
    have e := over.enters.symm.trans (same ▸ under.enters)
    exact different (congrArg Event.over (List.singleton_inj.mp e))
  have leftOver := swap_touches.mp (touches_of_visit over.leaves)
  have leftUnder := swap_touches.mp (touches_of_visit under.leaves)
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

private theorem cancel_parallel {left right : Crossing n × Nat} {middle : LabeledRows n} {a b u v : Event}
    (opposite : (left.1.sign == .positive) ≠ (right.1.sign == .positive))
    (different : b.over ≠ v.over)
    (over : ClearArc left right middle a b) (under : ClearArc left right middle u v)
    (front back : LabeledRows n) :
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
  rcases labeledRows_pair_order (rows := rows) atLeft atRight differentRows with ⟨front,middle,back,ordered⟩ | ⟨front,middle,back,wrapped⟩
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

private theorem same_gap_of_opposite_over_arc {left right : Crossing n × Nat}
    {middle : LabeledRows n} {a b : Event} (arc : ClearArc left right middle a b)
    (first : a.over = true) (second : b.over = true)
    (opposite : (left.1.sign == .positive) ≠ (right.1.sign == .positive)) :
    left.1.index = right.1.index := by
  have starts := over_visit_column arc.leaves first
  have ends := over_visit_column arc.enters second
  have position := congrArg (swap left.1.index.val) starts
  rw [swap_involutive] at position
  apply Fin.ext
  cases s : left.1.sign <;> cases t : right.1.sign
  · simp [s,t] at opposite
  · simp [s,t,swap] at position ends
    omega
  · simp [s,t,swap] at position ends
    omega
  · simp [s,t] at opposite

private theorem antiparallel_column {left right : Crossing n × Nat} {middle outer : LabeledRows n}
    {a b u v : Event} (forward : ClearArc left right middle a b) (reverse : ClearArc right left outer u v)
    (overA : a.over = true) (overB : b.over = true) (underV : v.over = false)
    (opposite : (left.1.sign == .positive) ≠ (right.1.sign == .positive)) :
    left.1.index = right.1.index ∧ ∃ x, touchesColumn left.1 x ∧
      ∀ row ∈ middle ++ outer, ¬ touchesColumn row.1 x := by
  have same := ClearArc.meetingColumn forward reverse (by simp [overA,underV])
  refine ⟨same_gap_of_opposite_over_arc forward overA overB opposite,forward.column,
    swap_touches.mp (touches_of_visit forward.leaves),?_⟩
  intro row member
  rcases List.mem_append.mp member with inside | wrapped
  · exact forward.clear row inside
  · exact same ▸ reverse.clear row wrapped

private theorem outer_pair {front middle back : LabeledRows n} {left right : Crossing n × Nat}
    (knot : IsKnot ⟨n,(front ++ left::(middle ++ right::back)).map Prod.fst⟩)
    (same : left.1.index = right.1.index) {column : Nat} (touch : touchesColumn left.1 column)
    (avoided : ∀ row ∈ middle ++ (back ++ front), ¬ touchesColumn row.1 column) :
    (left.1.index.val = 0 ∨ left.1.index.val+1 = n) ∧
    ∀ row ∈ front ++ middle ++ back, row.1.index ≠ left.1.index := by
  have onlyGap (i : Fin n) (incident : column = i.val ∨ column = i.val+1) : i = left.1.index := by
    have mem := GeneratorRepetition.generator_mem_of_isKnot _ knot i
    obtain ⟨letter,inWord,index⟩ := List.mem_map.mp mem
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp inWord
    have atColumn : touchesColumn row.1 column := by simpa [touchesColumn,index] using incident
    rcases List.mem_append.mp inRows with early | afterFront
    · exact False.elim (avoided row (by simp [early]) atColumn)
    · rcases List.mem_cons.mp afterFront with rfl | afterLeft
      · exact index.symm
      · rcases List.mem_append.mp afterLeft with mid | afterMiddle
        · exact False.elim (avoided row (by simp [mid]) atColumn)
        · rcases List.mem_cons.mp afterMiddle with rfl | late
          · exact index.symm.trans same.symm
          · exact False.elim (avoided row (by simp [late]) atColumn)
  have within := left.1.index.isLt
  have outer : column = 0 ∨ column = n := by
    apply Classical.byContradiction
    intro inner
    have positive : 0 < column := by omega
    have below : column < n := by unfold touchesColumn at touch; omega
    let before : Fin n := ⟨column-1,by omega⟩
    let after : Fin n := ⟨column,below⟩
    have both := (onlyGap before (.inr (by dsimp [before]; omega))).trans (onlyGap after (.inl rfl)).symm
    have eq : column-1 = column := congrArg Fin.val both
    omega
  refine ⟨?_,?_⟩
  · unfold touchesColumn at touch
    omega
  · intro row member eq
    have inRest : row ∈ middle ++ (back ++ front) := by
      simpa only [List.mem_append,or_assoc,or_left_comm,or_comm] using member
    exact avoided row inRest (by simpa only [touchesColumn,eq] using touch)

/-- The marked crossings of a checked antiparallel bigon are the only
two occurrences of one outer generator, and have opposite signs. -/
theorem braidCode_antiparallel_bigon_outerPair {source : Braid} {labels : List Nat}
    {code edited : Code} {c d : Nat} (read : braidCode source labels = some code)
    (bigon : (Move.bigon c d).apply code = some edited)
    (antiparallel : bigonSameDirection code c d = false) :
    ∃ (front middle back : List (Crossing source.gaps × Nat)) (left right : Crossing source.gaps × Nat),
      source.word.zip labels = front ++ left::(middle ++ right::back) ∧
      ((left.2 = c ∧ right.2 = d) ∨ (left.2 = d ∧ right.2 = c)) ∧
      left.1.index = right.1.index ∧ right.1.sign = left.1.sign.flip ∧
      (left.1.index.val = 0 ∨ left.1.index.val+1 = source.gaps) ∧
      ∀ row ∈ front ++ middle ++ back, row.1.index ≠ left.1.index := by
  obtain ⟨n,word⟩ := source
  let rows := word.zip labels
  have ⟨length,distinct,knot⟩ := (braidCode_isSome_iff ⟨n,word⟩ labels).mp (by simp [read])
  have listed : rows.map Prod.fst = word := List.map_fst_zip (Nat.le_of_eq length)
  have unique : (rows.map Prod.snd).Nodup := by
    rw [List.map_snd_zip (Nat.le_of_eq length.symm)]
    exact distinct
  obtain ⟨different,a,b,overPair,cA,dB,overA,overB,sign⟩ := bigon_over_visits bigon
  obtain ⟨u,v,underPair,underU,underV,underOrder⟩ := bigon_under_visits bigon
  have reverseOrder : u.crossing = d ∧ v.crossing = c := by
    rcases underOrder with reverse | forward
    · exact reverse
    · have also : bigonSameDirection code c d = true :=
        List.any_eq_true.mpr ⟨(u,v),underPair,by simp [underU,underV,forward.1,forward.2]⟩
      rw [also] at antiparallel
      contradiction
  obtain ⟨left,atLeft,aLabel,aSign⟩ := braidCode_visit_row read (List.of_mem_zip overPair).1
  have inCode : b ∈ code := (List.mem_append.mp (List.of_mem_zip overPair).2).elim
    List.mem_of_mem_drop List.mem_of_mem_take
  obtain ⟨right,atRight,bLabel,bSign⟩ := braidCode_visit_row read inCode
  have wide : 0 < n := Nat.zero_lt_of_lt left.1.index.isLt
  have opposite : (left.1.sign == .positive) ≠ (right.1.sign == .positive) := by rwa [aSign,bSign] at sign
  have flipped : right.1.sign = left.1.sign.flip := by
    cases first : left.1.sign <;> cases second : right.1.sign <;>
      simp [first,second,Sign.flip] at opposite ⊢
  have backFlip : left.1.sign = right.1.sign.flip := by rw [flipped]; cases left.1.sign <;> rfl
  have leftLabel := aLabel.symm.trans cA
  have rightLabel := bLabel.symm.trans dB
  have uLabel : u.crossing = right.2 := reverseOrder.1.trans rightLabel.symm
  have vLabel : v.crossing = left.2 := reverseOrder.2.trans leftLabel.symm
  have differentRows : left ≠ right := fun same =>
    different (leftLabel.symm.trans ((congrArg Prod.snd same).trans rightLabel))
  have overArc := braidCode_adjacent_cases read wide overPair
  have underArc := braidCode_adjacent_cases read wide underPair
  change (∃ x, (a,b) ∈ linearPairs (strandVisits rows x)) ∨
    ∃ x, (strandVisits rows x).getLast? = some a ∧
    (strandVisits rows (followRows rows x)).head? = some b at overArc
  change (∃ x, (u,v) ∈ linearPairs (strandVisits rows x)) ∨
    ∃ x, (strandVisits rows x).getLast? = some u ∧
    (strandVisits rows (followRows rows x)).head? = some v at underArc
  rcases labeledRows_pair_order (rows := rows) atLeft atRight differentRows with ⟨front,middle,back,ordered⟩ | ⟨front,middle,back,wrapped⟩
  · simp only [ordered] at overArc underArc unique
    obtain ⟨forward⟩ := clearArc_ordered aLabel bLabel unique overArc
    obtain ⟨reverse⟩ := clearArc_wrapped uLabel vLabel unique underArc
    obtain ⟨same,column,touch,avoided⟩ := antiparallel_column forward reverse overA overB underV opposite
    have knotRows := knot
    change IsKnot ⟨n,word⟩ at knotRows
    rw [← listed,ordered] at knotRows
    exact ⟨front,middle,back,left,right,ordered,.inl ⟨leftLabel,rightLabel⟩,same,flipped,
      outer_pair knotRows same touch avoided⟩
  · simp only [wrapped] at overArc underArc unique
    obtain ⟨forward⟩ := clearArc_wrapped aLabel bLabel unique overArc
    obtain ⟨reverse⟩ := clearArc_ordered uLabel vLabel unique underArc
    obtain ⟨same,column,touch,avoided⟩ := antiparallel_column forward reverse overA overB underV opposite
    have knotRows := knot
    change IsKnot ⟨n,word⟩ at knotRows
    rw [← listed,wrapped] at knotRows
    refine ⟨front,middle,back,right,left,wrapped,.inr ⟨rightLabel,leftLabel⟩,same.symm,backFlip,?_⟩
    apply outer_pair knotRows same.symm
    · simpa only [touchesColumn,same] using touch
    · intro row member
      exact avoided row (by simpa only [List.mem_append,or_comm,or_left_comm,or_assoc] using member)

private theorem exchange_atRight (front middle back : BraidWord n) (i : Fin n) (s : Sign)
    (last : i.val+1 = n) (unique : ∀ c ∈ front ++ middle ++ back, c.index ≠ i) :
    MarkovEquivalent ⟨n,front ++ ⟨i,s⟩ :: (middle ++ ⟨i,s.flip⟩ :: back)⟩
      ⟨n,front ++ ⟨i,s.flip⟩ :: (middle ++ ⟨i,s⟩ :: back)⟩ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have same : i = Fin.last n := Fin.ext (by simpa using Nat.add_right_cancel last)
    subst i
    apply BraidExchange.exchange_in_context
    intro c member
    have inRest : c ∈ front ++ middle ++ back := by
      simpa only [List.mem_append,or_assoc,or_comm,or_left_comm] using member
    have different : c.index.val ≠ n := fun eq => unique c inRest (Fin.ext eq)
    have fit : c.index.val < n+1 := c.index.isLt
    omega

private theorem exchange_atOuter (front middle back : BraidWord n) (i : Fin n) (s : Sign)
    (outer : i.val = 0 ∨ i.val+1 = n) (unique : ∀ c ∈ front ++ middle ++ back, c.index ≠ i) :
    MarkovEquivalent ⟨n,front ++ ⟨i,s⟩ :: (middle ++ ⟨i,s.flip⟩ :: back)⟩
      ⟨n,front ++ ⟨i,s.flip⟩ :: (middle ++ ⟨i,s⟩ :: back)⟩ := by
  rcases outer with first | last
  · let before : Braid := ⟨n,front ++ ⟨i,s⟩ :: (middle ++ ⟨i,s.flip⟩ :: back)⟩
    let after : Braid := ⟨n,front ++ ⟨i,s.flip⟩ :: (middle ++ ⟨i,s⟩ :: back)⟩
    let reflect := @HorizontalReflection.reflectCrossing n
    have edge : i.rev.val+1 = n := by
      have inside := i.isLt
      simp only [Fin.val_rev,first]
      omega
    have reflectUnique : ∀ c ∈ front.map reflect ++ middle.map reflect ++ back.map reflect,
        c.index ≠ i.rev := by
      intro c member eq
      rw [← List.map_append,← List.map_append] at member
      obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp member
      exact unique row inRows (by simpa only [reflect,HorizontalReflection.reflectCrossing,Fin.rev_rev] using congrArg Fin.rev eq)
    have move := exchange_atRight (front.map reflect) (middle.map reflect) (back.map reflect)
      i.rev s edge reflectUnique
    have reflected : MarkovEquivalent (BraidOrderSymmetry.reflectWord before)
        (BraidOrderSymmetry.reflectWord after) := by
      simpa only [before,after,reflect,BraidOrderSymmetry.reflectWord,HorizontalReflection.reflectCrossing,List.map_append,List.map_cons] using move
    simpa only [BraidOrderSymmetry.reflectWord_twice] using BraidOrderSymmetry.markov_reflectWord reflected
  · exact exchange_atRight front middle back i s last unique

/-- An antiparallel bigon admits a Markov exchange of precisely its
two marked crossings, preserving the braid cut and all other letters. -/
theorem braidCode_antiparallel_bigon_markov_exchange {source : Braid} {labels : List Nat}
    {code edited : Code} {c d : Nat} (read : braidCode source labels = some code)
    (bigon : (Move.bigon c d).apply code = some edited)
    (antiparallel : bigonSameDirection code c d = false) :
    ∃ (front middle back : List (Crossing source.gaps × Nat)) (left right : Crossing source.gaps × Nat),
      source.word.zip labels = front ++ left::(middle ++ right::back) ∧
      ((left.2 = c ∧ right.2 = d) ∨ (left.2 = d ∧ right.2 = c)) ∧
      MarkovEquivalent source ⟨source.gaps,front.map Prod.fst ++ ⟨left.1.index,left.1.sign.flip⟩ ::
        (middle.map Prod.fst ++ ⟨right.1.index,right.1.sign.flip⟩ :: back.map Prod.fst)⟩ := by
  obtain ⟨n,word⟩ := source
  obtain ⟨front,middle,back,left,right,split,marked,same,flipped,outer,unique⟩ :=
    braidCode_antiparallel_bigon_outerPair read bigon antiparallel
  have ⟨length,_,_⟩ := (braidCode_isSome_iff ⟨n,word⟩ labels).mp (by simp [read])
  have listed : (word.zip labels).map Prod.fst = word := List.map_fst_zip (Nat.le_of_eq length)
  have noOther : ∀ cross ∈ front.map Prod.fst ++ middle.map Prod.fst ++ back.map Prod.fst,
      cross.index ≠ left.1.index := by
    intro cross member
    rw [← List.map_append,← List.map_append] at member
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp member
    exact unique row inRows
  have moved := exchange_atOuter (front.map Prod.fst) (middle.map Prod.fst) (back.map Prod.fst)
    left.1.index left.1.sign outer noOther
  have first : (⟨left.1.index,left.1.sign⟩ : Crossing n) = left.1 := by cases left.1; rfl
  have second : (⟨left.1.index,left.1.sign.flip⟩ : Crossing n) = right.1 := by
    rw [same,← flipped]
  have wordEq : word = front.map Prod.fst ++ left.1 :: (middle.map Prod.fst ++ right.1 :: back.map Prod.fst) := by
    rw [← listed,split,List.map_append,List.map_cons,List.map_append,List.map_cons]
  refine ⟨front,middle,back,left,right,split,marked,?_⟩
  rw [first,second,← wordEq] at moved
  have again : right.1.sign.flip = left.1.sign := by rw [flipped]; cases left.1.sign <;> rfl
  have targetFirst : (⟨left.1.index,left.1.sign.flip⟩ : Crossing n) = right.1 := second
  have targetSecond : (⟨right.1.index,right.1.sign.flip⟩ : Crossing n) = left.1 := by
    rw [← same,again]
  rwa [targetFirst,targetSecond]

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

/-- The two antiparallel deletions before and after the Markov exchange
give matching planar codes. -/
structure BraidBigonExchange (source : Braid) (labels : List Nat) (c d : Nat) where
  target : Braid
  markov : MarkovEquivalent source target
  width : target.gaps = source.gaps
  length : target.word.length = source.word.length
  startCode : Code
  targetCode : Code
  deletedCode : Code
  exchangedDeletion : Code
  startRead : braidCode source labels = some startCode
  exchangedRead : braidCode target labels = some targetCode
  deleted : (Move.bigon c d).apply startCode = some deletedCode
  deletedAfterExchange : (Move.bigon d c).apply targetCode = some exchangedDeletion
  matched : cyclicLabelMatch deletedCode exchangedDeletion = true

/-- Exchange the two outer crossings of an antiparallel bigon and check
the planar deletion at both ends of the exchange. -/
def replayBraidBigonExchange (source : Braid) (labels : List Nat) (c d : Nat) :
    Option (BraidBigonExchange source labels c d) := do
  let start ← (braidCode source labels).attach
  let deleted ← ((Move.bigon c d).apply start.val).attach
  if bigonSameDirection start.val c d then none
  else
    let i ← labels.idxOf? c
    let j ← labels.idxOf? d
    [false,true].findSome? fun atLeft => do
      let target ← BraidMarkovReplay.applyEdit source (.exchange (min i j) (max i j) atLeft)
      let after ← (braidCode target.val labels).attach
      let alternate ← ((Move.bigon d c).apply after.val).attach
      if check : target.val.gaps = source.gaps ∧ target.val.word.length = source.word.length ∧
          cyclicLabelMatch deleted.val alternate.val = true then
        some ⟨target.val,target.property,check.1,check.2.1,start.val,after.val,deleted.val,alternate.val,
          start.property,after.property,deleted.property,alternate.property,check.2.2⟩
      else none

end Jones.GaussReidemeister
