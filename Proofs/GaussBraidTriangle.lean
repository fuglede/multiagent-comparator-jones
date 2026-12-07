import Proofs.GaussBraidMoveReplay
import Proofs.BraidWindowReplay
import Proofs.GaussBraidArc

/-! Lift a planar Reidemeister III move through distant commutations
and a signed braid relation. -/

namespace Jones.GaussReidemeister

open ClosurePermutation CyclicAdjacency

private theorem over_at_left {row : Crossing n × Nat} {column : Nat} {event : Event}
    (visit : visitAt row column = [event]) (pos : column = row.1.index.val) :
    event.over = !(row.1.sign == .positive) := by
  simpa only [pos,ite_true] using visitAt_over_eq visit

private theorem over_at_right {row : Crossing n × Nat} {column : Nat} {event : Event}
    (visit : visitAt row column = [event]) (pos : column = row.1.index.val+1) :
    event.over = (row.1.sign == .positive) := by
  have other : column ≠ row.1.index.val := by omega
  simpa only [other,ite_false] using visitAt_over_eq visit

private theorem middle_gap_of_triangle {a b c : Crossing n × Nat} {left right : LabeledRows n}
    {u v w x y z : Event}
    (first : ClearArc a b left u v) (second : ClearArc b c right w x)
    (direct : ClearArc a c (left ++ b::right) y z)
    (atA : u.over ≠ y.over) (atB : v.over ≠ w.over)
    (height : u.over = v.over ∨ w.over = x.over ∨ y.over = z.over) :
    let i := a.1.index
    let j := b.1.index
    c.1.index = i ∧ (i.val+1 = j.val ∨ j.val+1 = i.val) ∧
      (!(a.1.sign == c.1.sign && a.1.sign != b.1.sign)) = true := by
  dsimp only
  let near := first.column
  let far := direct.column
  have exits : second.column = near := second.meetingColumn first atB.symm
  have distinct : near ≠ far := by
    intro same
    have sameCol : first.column = direct.column := same
    have sameVisit := first.leaves.symm.trans (sameCol ▸ direct.leaves)
    exact atA (congrArg Event.over (List.singleton_inj.mp sameVisit))
  have an : touchesColumn a.1 near := swap_touches.mp (touches_of_visit first.leaves)
  have af : touchesColumn a.1 far := swap_touches.mp (touches_of_visit direct.leaves)
  have bn : touchesColumn b.1 near := touches_of_visit first.enters
  have bf : ¬ touchesColumn b.1 far := direct.clear b (by simp)
  have enterC : visitAt c near = [x] := exits ▸ second.enters
  have leaveB : visitAt b (swap b.1.index.val near) = [w] := exits ▸ second.leaves
  have cn : touchesColumn c.1 near := touches_of_visit enterC
  have cf : touchesColumn c.1 far := touches_of_visit direct.enters
  simp only [touchesColumn,not_or] at an af bn bf cn cf
  refine ⟨Fin.ext (by omega),by omega,?_⟩
  rcases an with low | high
  · have farA : far = a.1.index.val+1 := by omega
    have nearB : near = b.1.index.val+1 := by omega
    have nearC : near = c.1.index.val := by omega
    have farC : far = c.1.index.val+1 := by omega
    have leaveNearA : swap a.1.index.val near = a.1.index.val+1 := by simp [low,swap]
    have leaveFarA : swap a.1.index.val far = a.1.index.val := by simp [farA,swap]
    have leaveNearB : swap b.1.index.val near = b.1.index.val := by simp [nearB,swap]
    rw [over_at_right first.leaves leaveNearA,over_at_right first.enters nearB,
      over_at_left leaveB leaveNearB,over_at_left enterC nearC,
      over_at_left direct.leaves leaveFarA,over_at_right direct.enters farC] at height
    cases sa : a.1.sign <;> cases sb : b.1.sign <;> cases sc : c.1.sign <;>
      simp [sa,sb,sc] at height ⊢
  · have farA : far = a.1.index.val := by omega
    have nearB : near = b.1.index.val := by omega
    have nearC : near = c.1.index.val+1 := by omega
    have farC : far = c.1.index.val := by omega
    have leaveNearA : swap a.1.index.val near = a.1.index.val := by simp [high,swap]
    have leaveFarA : swap a.1.index.val far = a.1.index.val+1 := by simp [farA,swap]
    have leaveNearB : swap b.1.index.val near = b.1.index.val+1 := by simp [nearB,swap]
    rw [over_at_left first.leaves leaveNearA,over_at_left first.enters nearB,
      over_at_right leaveB leaveNearB,over_at_right enterC nearC,
      over_at_right direct.leaves leaveFarA,over_at_left direct.enters farC] at height
    cases sa : a.1.sign <;> cases sb : b.1.sign <;> cases sc : c.1.sign <;>
      simp [sa,sb,sc] at height ⊢

/-- Three forward strand passages around a triangle permit a braid
relation, with distant commutations before and after the middle crossing. -/
theorem clear_triangle_markov {a b c : Crossing n × Nat} {left right : LabeledRows n}
    {u v w x y z : Event}
    (first : ClearArc a b left u v) (second : ClearArc b c right w x)
    (direct : ClearArc a c (left ++ b::right) y z)
    (atA : u.over ≠ y.over) (atB : v.over ≠ w.over)
    (height : u.over = v.over ∨ w.over = x.over ∨ y.over = z.over)
    (front back : BraidWord n) :
    MarkovEquivalent
      ⟨n,front ++ a.1 :: (left.map Prod.fst ++ b.1 :: (right.map Prod.fst ++ c.1 :: back))⟩
      ⟨n,front ++ left.map Prod.fst ++
        [⟨b.1.index,c.1.sign⟩,⟨a.1.index,b.1.sign⟩,⟨b.1.index,a.1.sign⟩] ++ right.map Prod.fst ++ back⟩ := by
  have ⟨same,adjacent,allowed⟩ := middle_gap_of_triangle first second direct atA atB height
  have pathsMeet : second.column = first.column := second.meetingColumn first atB.symm
  have distinct : first.column ≠ direct.column := by
    intro eq
    have visits := first.leaves.symm.trans (eq ▸ direct.leaves)
    exact atA (congrArg Event.over (List.singleton_inj.mp visits))
  have touchA₁ := swap_touches.mp (touches_of_visit first.leaves)
  have touchA₂ := swap_touches.mp (touches_of_visit direct.leaves)
  have touchC₁ := pathsMeet ▸ touches_of_visit second.enters
  have touchC₂ := touches_of_visit direct.enters
  have clearLeft (d : Crossing n) (member : d ∈ left.map Prod.fst) :
      a.1.index.val+1 < d.index.val ∨ d.index.val+1 < a.1.index.val := by
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp member
    have avoid₁ := first.clear row inRows
    have avoid₂ := direct.clear row (List.mem_append_left _ inRows)
    simp only [touchesColumn,not_or] at touchA₁ touchA₂ avoid₁ avoid₂
    omega
  have clearRight (d : Crossing n) (member : d ∈ right.map Prod.fst) :
      c.1.index.val+1 < d.index.val ∨ d.index.val+1 < c.1.index.val := by
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp member
    have avoid₁ := pathsMeet ▸ second.clear row inRows
    have avoid₂ := direct.clear row (List.mem_append_right _ (List.mem_cons_of_mem _ inRows))
    simp only [touchesColumn,not_or] at touchC₁ touchC₂ avoid₁ avoid₂
    omega
  have replaced := SignedArtin.braid_of_non_alternating _ _ _ _ _ adjacent allowed
  have eta (crossing : Crossing n) : (⟨crossing.index,crossing.sign⟩ : Crossing n) = crossing := rfl
  have last : (⟨a.1.index,c.1.sign⟩ : Crossing n) = c.1 := by rw [← same]
  simp only [last,eta] at replaced
  have unchanged := BraidWindowReplay.braidBetween _ _ a.1 b.1 c.1 _ clearLeft clearRight replaced
  have move := (unchanged.context front back).markov
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using move

/-- A directed consecutive pair with specified crossing labels. -/
structure TrianglePassage (code : Code) (fromLabel toLabel : Nat) where
  start : Event
  finish : Event
  adjacent : (start,finish) ∈ cyclicPairs code
  startLabel : start.crossing = fromLabel
  finishLabel : finish.crossing = toLabel

/-- The three sides of a triangle in forward order. The first and second
sides meet at distinct visits of the middle crossing. -/
structure ForwardTriangle (code : Code) (a b c : Nat) where
  first : TrianglePassage code a b
  second : TrianglePassage code b c
  direct : TrianglePassage code a c
  distinctFirst : first.start.over ≠ direct.start.over
  distinctMiddle : first.finish.over ≠ second.start.over
  height : first.start.over = first.finish.over ∨
    second.start.over = second.finish.over ∨ direct.start.over = direct.finish.over

/-- The three rows occur in cyclic order, with the original cut allowed
before any of the three. -/
inductive TriangleRowOrder (rows : LabeledRows n) (a b c : Crossing n × Nat) : Prop where
  | first (front left right back : LabeledRows n)
      (shape : rows = front ++ a::(left ++ b::(right ++ c::back)))
  | second (front right rest back : LabeledRows n)
      (shape : rows = front ++ b::(right ++ c::(rest ++ a::back)))
  | third (front rest left back : LabeledRows n)
      (shape : rows = front ++ c::(rest ++ a::(left ++ b::back)))

theorem TrianglePassage.of_ordered {source : Braid} {labels : List Nat} {code : Code}
    {a b : Crossing source.gaps × Nat} {front middle back : LabeledRows source.gaps}
    (passage : TrianglePassage code a.2 b.2) (read : braidCode source labels = some code)
    (shape : source.word.zip labels = front ++ a::(middle ++ b::back)) :
    Nonempty (ClearArc a b middle passage.start passage.finish) := by
  have ⟨len,unique,_⟩ := (braidCode_isSome_iff source labels).mp (by simp [read])
  have rowLabels : ((source.word.zip labels).map Prod.snd).Nodup := by
    rwa [List.map_snd_zip (Nat.le_of_eq len.symm)]
  have split := braidCode_adjacent_cases read (Nat.zero_lt_of_lt a.1.index.isLt) passage.adjacent
  dsimp only at split
  rw [shape] at rowLabels split
  exact clearArc_ordered passage.startLabel passage.finishLabel rowLabels split

theorem TrianglePassage.of_wrapped {source : Braid} {labels : List Nat} {code : Code}
    {a b : Crossing source.gaps × Nat} {front middle back : LabeledRows source.gaps}
    (passage : TrianglePassage code a.2 b.2) (read : braidCode source labels = some code)
    (shape : source.word.zip labels = front ++ b::(middle ++ a::back)) :
    Nonempty (ClearArc a b (back ++ front) passage.start passage.finish) := by
  have ⟨len,unique,_⟩ := (braidCode_isSome_iff source labels).mp (by simp [read])
  have rowLabels : ((source.word.zip labels).map Prod.snd).Nodup := by
    rwa [List.map_snd_zip (Nat.le_of_eq len.symm)]
  have split := braidCode_adjacent_cases read (Nat.zero_lt_of_lt a.1.index.isLt) passage.adjacent
  dsimp only at split
  rw [shape] at rowLabels split
  exact clearArc_wrapped passage.startLabel passage.finishLabel rowLabels split

/-- The braid word after a forward triangle rewrite at the given cut. -/
def triangleRewrittenWord (front left right back : LabeledRows n) (a b c : Crossing n × Nat) :
    BraidWord n :=
  front.map Prod.fst ++ left.map Prod.fst ++
    [⟨b.1.index,c.1.sign⟩,⟨a.1.index,b.1.sign⟩,⟨b.1.index,a.1.sign⟩] ++ right.map Prod.fst ++ back.map Prod.fst

private theorem finish_triangle {source : Braid} {labels : List Nat} {code : Code}
    {a b c : Crossing source.gaps × Nat} {cutFront cutBack front left right back : LabeledRows source.gaps}
    (arcs : ForwardTriangle code a.2 b.2 c.2)
    (first : ClearArc a b left arcs.first.start arcs.first.finish)
    (second : ClearArc b c right arcs.second.start arcs.second.finish)
    (direct : ClearArc a c (left ++ b::right) arcs.direct.start arcs.direct.finish)
    (listed : (source.word.zip labels).map Prod.fst = source.word)
    (original : source.word.zip labels = cutFront ++ cutBack)
    (rotated : cutBack ++ cutFront = front ++ a::(left ++ b::(right ++ c::back))) :
    MarkovEquivalent source ⟨source.gaps,triangleRewrittenWord front left right back a b c⟩ := by
  have move := clear_triangle_markov first second direct arcs.distinctFirst arcs.distinctMiddle arcs.height
    (front.map Prod.fst) (back.map Prod.fst)
  have cut : MarkovEquivalent source ⟨source.gaps,(front ++ a::(left ++ b::(right ++ c::back))).map Prod.fst⟩ := by
    obtain ⟨n,word⟩ := source
    have cycle := MarkovEquivalent.step (.cycle (cutFront.map Prod.fst) (cutBack.map Prod.fst))
    simpa only [← List.map_append,← original,listed,rotated] using cycle
  have cut' : MarkovEquivalent source ⟨source.gaps,front.map Prod.fst ++ a.1 ::
      (left.map Prod.fst ++ b.1 :: (right.map Prod.fst ++ c.1 :: back.map Prod.fst))⟩ := by
    simpa only [List.map_append,List.map_cons] using cut
  exact cut'.trans move

/-- Every forward triangle whose marked rows are in the same cyclic
order admits the specified signed Artin rewrite. The cut witness records
where the three marked rows occur relative to the intervening blocks. -/
private theorem braidCode_forward_triangle_markov_of_order {source : Braid} {labels : List Nat} {code : Code}
    {a b c : Crossing source.gaps × Nat} (read : braidCode source labels = some code)
    (arcs : ForwardTriangle code a.2 b.2 c.2) (order : TriangleRowOrder (source.word.zip labels) a b c) :
    ∃ (cutFront cutBack front left right back : LabeledRows source.gaps),
      source.word.zip labels = cutFront ++ cutBack ∧
      cutBack ++ cutFront = front ++ a::(left ++ b::(right ++ c::back)) ∧
      MarkovEquivalent source ⟨source.gaps,triangleRewrittenWord front left right back a b c⟩ := by
  have ⟨len,_,_⟩ := (braidCode_isSome_iff source labels).mp (by simp [read])
  have listed : (source.word.zip labels).map Prod.fst = source.word := List.map_fst_zip (Nat.le_of_eq len)
  cases order with
  | first front left right back shape =>
    obtain ⟨ab⟩ := arcs.first.of_ordered read shape
    obtain ⟨bc⟩ := arcs.second.of_ordered (front := front ++ a::left) read (by simpa [List.append_assoc] using shape)
    obtain ⟨ac⟩ := arcs.direct.of_ordered (middle := left ++ b::right) read (by simpa [List.append_assoc] using shape)
    have original : source.word.zip labels = [] ++ (front ++ a::(left ++ b::(right ++ c::back))) := shape
    have rotation : (front ++ a::(left ++ b::(right ++ c::back))) ++ [] =
        front ++ a::(left ++ b::(right ++ c::back)) := List.append_nil _
    exact ⟨[],_,front,left,right,back,original,rotation,finish_triangle arcs ab bc ac listed original rotation⟩
  | second front right rest back shape =>
    obtain ⟨ab⟩ := arcs.first.of_wrapped (middle := right ++ c::rest) read (by simpa [List.append_assoc] using shape)
    obtain ⟨bc⟩ := arcs.second.of_ordered read shape
    obtain ⟨ac⟩ := arcs.direct.of_wrapped (front := front ++ b::right) read (by simpa [List.append_assoc] using shape)
    have ac' : ClearArc a c ((back ++ front) ++ b::right) arcs.direct.start arcs.direct.finish := by
      simpa only [List.append_assoc] using ac
    have original : source.word.zip labels = (front ++ b::(right ++ c::rest)) ++ (a::back) := by
      simpa only [List.append_assoc,List.cons_append] using shape
    have rotation : (a::back) ++ (front ++ b::(right ++ c::rest)) =
        [] ++ a::((back ++ front) ++ b::(right ++ c::rest)) := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,_,[],back ++ front,right,rest,original,rotation,finish_triangle arcs ab bc ac' listed original rotation⟩
  | third front rest left back shape =>
    obtain ⟨ab⟩ := arcs.first.of_ordered (front := front ++ c::rest) read (by simpa [List.append_assoc] using shape)
    obtain ⟨bc⟩ := arcs.second.of_wrapped (middle := rest ++ a::left) read (by simpa [List.append_assoc] using shape)
    obtain ⟨ac⟩ := arcs.direct.of_wrapped read shape
    have ac' : ClearArc a c (left ++ b::(back ++ front)) arcs.direct.start arcs.direct.finish := by
      simpa only [List.append_assoc,List.cons_append] using ac
    have original : source.word.zip labels = (front ++ c::rest) ++ (a::(left ++ b::back)) := by
      simpa only [List.append_assoc,List.cons_append] using shape
    have rotation : (a::(left ++ b::back)) ++ (front ++ c::rest) =
        [] ++ a::(left ++ b::((back ++ front) ++ c::rest)) := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,_,[],left,back ++ front,rest,original,rotation,finish_triangle arcs ab bc ac' listed original rotation⟩

private theorem triangle_row_orders {rows : LabeledRows n} {a b c : Crossing n × Nat}
    (inA : a ∈ rows) (inB : b ∈ rows) (inC : c ∈ rows) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    TriangleRowOrder rows a b c ∨ TriangleRowOrder rows b a c := by
  rcases labeledRows_pair_order inA inB ab with ⟨front,middle,back,abOrder⟩ | ⟨front,middle,back,baOrder⟩
  · have member := abOrder ▸ inC
    simp only [List.mem_append,List.mem_cons] at member
    rcases member with left | eqA | between | eqB | right
    · obtain ⟨lead,lag,rfl⟩ := List.append_of_mem left
      exact .inl (.third lead lag middle back (by simpa only [List.append_assoc,List.cons_append] using abOrder))
    · exact False.elim (ac eqA.symm)
    · obtain ⟨lead,lag,rfl⟩ := List.append_of_mem between
      exact .inr (.second front lead lag back (by simpa only [List.append_assoc,List.cons_append] using abOrder))
    · exact False.elim (bc eqB.symm)
    · obtain ⟨lead,lag,rfl⟩ := List.append_of_mem right
      exact .inl (.first front middle lead lag abOrder)
  · have member := baOrder ▸ inC
    simp only [List.mem_append,List.mem_cons] at member
    rcases member with left | eqB | between | eqA | right
    · obtain ⟨lead,lag,rfl⟩ := List.append_of_mem left
      exact .inr (.third lead lag middle back (by simpa only [List.append_assoc,List.cons_append] using baOrder))
    · exact False.elim (bc eqB.symm)
    · obtain ⟨lead,lag,rfl⟩ := List.append_of_mem between
      exact .inl (.second front lead lag back (by simpa only [List.append_assoc,List.cons_append] using baOrder))
    · exact False.elim (ac eqA.symm)
    · obtain ⟨lead,lag,rfl⟩ := List.append_of_mem right
      exact .inr (.first front middle lead lag baOrder)

private theorem triangle_forbids_reversed {a b c : Crossing n × Nat} {left right : LabeledRows n}
    {u v w x : Event} (first : ClearArc a b left u v) (second : ClearArc b c right w x)
    (turns : v.over ≠ w.over) (throughA : a ∈ right) : False := by
  have column := second.meetingColumn first turns.symm
  have touches := swap_touches.mp (touches_of_visit first.leaves)
  exact second.clear a throughA (column ▸ touches)

/-- Two directed passages on opposite visits at the middle crossing
force the cyclic row order of their three endpoints. -/
theorem braidCode_passage_pair_rowOrder {source : Braid} {labels : List Nat} {code : Code}
    {a b c : Crossing source.gaps × Nat} (read : braidCode source labels = some code)
    (left : TrianglePassage code a.2 b.2) (right : TrianglePassage code b.2 c.2)
    (different : left.finish.over ≠ right.start.over)
    (inA : a ∈ source.word.zip labels) (inB : b ∈ source.word.zip labels) (inC : c ∈ source.word.zip labels)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    TriangleRowOrder (source.word.zip labels) a b c := by
  rcases triangle_row_orders inA inB inC ab ac bc with ordered | reversed
  · exact ordered
  · exfalso
    cases reversed with
    | first front beforeA afterA back shape =>
      obtain ⟨first⟩ := left.of_wrapped (middle := beforeA) (back := afterA ++ c::back) read shape
      obtain ⟨second⟩ := right.of_ordered (middle := beforeA ++ a::afterA) read
        (by simpa only [List.append_assoc,List.cons_append] using shape)
      exact triangle_forbids_reversed first second different (by simp)
    | second front beforeC afterC back shape =>
      obtain ⟨first⟩ := left.of_ordered (middle := beforeC ++ c::afterC) read
        (by simpa only [List.append_assoc,List.cons_append] using shape)
      obtain ⟨second⟩ := right.of_wrapped (front := front ++ a::beforeC) read
        (by simpa only [List.append_assoc,List.cons_append] using shape)
      exact triangle_forbids_reversed first second different (by simp)
    | third front beforeB afterB back shape =>
      obtain ⟨first⟩ := left.of_wrapped (front := front ++ c::beforeB) read
        (by simpa only [List.append_assoc,List.cons_append] using shape)
      obtain ⟨second⟩ := right.of_wrapped (back := afterB ++ a::back) read shape
      exact triangle_forbids_reversed first second different (by simp)

/-- A forward triangle forces its three marked rows into the indicated cyclic order. -/
theorem braidCode_forward_triangle_rowOrder {source : Braid} {labels : List Nat} {code : Code}
    {a b c : Crossing source.gaps × Nat} (read : braidCode source labels = some code)
    (arcs : ForwardTriangle code a.2 b.2 c.2)
    (inA : a ∈ source.word.zip labels) (inB : b ∈ source.word.zip labels) (inC : c ∈ source.word.zip labels)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    TriangleRowOrder (source.word.zip labels) a b c :=
  braidCode_passage_pair_rowOrder read arcs.first arcs.second arcs.distinctMiddle inA inB inC ab ac bc

private theorem finish_mem_cyclicPairs {code : Code} {e f : Event}
    (member : (e,f) ∈ cyclicPairs code) : f ∈ code :=
  (List.mem_append.mp (List.of_mem_zip member).2).elim List.mem_of_mem_drop List.mem_of_mem_take

/-- A forward triangle between three distinct labels admits the explicit
signed braid rewrite, including the cyclic change of cut when needed. -/
theorem braidCode_forward_triangle_markov {source : Braid} {labels : List Nat} {code : Code}
    {a b c : Nat} (read : braidCode source labels = some code) (arcs : ForwardTriangle code a b c)
    (distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ (first middle last : Crossing source.gaps × Nat)
      (cutFront cutBack front left right back : LabeledRows source.gaps),
      first.2 = a ∧ middle.2 = b ∧ last.2 = c ∧
      source.word.zip labels = cutFront ++ cutBack ∧
      cutBack ++ cutFront = front ++ first::(left ++ middle::(right ++ last::back)) ∧
      MarkovEquivalent source ⟨source.gaps,triangleRewrittenWord front left right back first middle last⟩ := by
  obtain ⟨first,inA,labelA,_⟩ := braidCode_visit_row read (List.of_mem_zip arcs.first.adjacent).1
  obtain ⟨middle,inB,labelB,_⟩ := braidCode_visit_row read (finish_mem_cyclicPairs arcs.first.adjacent)
  obtain ⟨last,inC,labelC,_⟩ := braidCode_visit_row read (finish_mem_cyclicPairs arcs.second.adjacent)
  have firstLabel := labelA.symm.trans arcs.first.startLabel
  have middleLabel := labelB.symm.trans arcs.first.finishLabel
  have lastLabel := labelC.symm.trans arcs.second.finishLabel
  have oriented : ForwardTriangle code first.2 middle.2 last.2 := by
    rwa [firstLabel,middleLabel,lastLabel]
  have ab : first ≠ middle := fun eq => distinct.1 (firstLabel.symm.trans ((congrArg Prod.snd eq).trans middleLabel))
  have ac : first ≠ last := fun eq => distinct.2.1 (firstLabel.symm.trans ((congrArg Prod.snd eq).trans lastLabel))
  have bc : middle ≠ last := fun eq => distinct.2.2 (middleLabel.symm.trans ((congrArg Prod.snd eq).trans lastLabel))
  have order := braidCode_forward_triangle_rowOrder read oriented inA inB inC ab ac bc
  obtain ⟨cutFront,cutBack,front,left,right,back,original,rotated,markov⟩ :=
    braidCode_forward_triangle_markov_of_order read oriented order
  exact ⟨first,middle,last,cutFront,cutBack,front,left,right,back,firstLabel,middleLabel,lastLabel,
    original,rotated,markov⟩

private def triangleLabels (code : Code) (top bottom middle : Nat) : List Nat :=
  ([top,bottom,middle].flatMap fun i => [i,(i+1)%code.length]).filterMap
    (fun i => (code[i]?).map Event.crossing) |>.eraseDups

private def replayTriangleAtCut (source : Braid) (labels : List Nat) (move : Move)
    (start : { g // braidCode source labels = some g })
    (edited : { g // move.apply start.val = some g }) (positions : List Nat) (cut : Nat) :
    Option (BraidDiagramLift source labels move 0 0) := do
  let offsets := positions.map fun i => (i+labels.length-cut)%labels.length
  let [second,third] := offsets.filter (· != 0) | none
  let j := min second third
  let k := max second third
  let rotated ← BraidMarkovReplay.applyEdit source (.fixed source.gaps [.cycle cut])
  let rewrote ← BraidWindowReplay.braidAt rotated.val.word 0 j k
  let rotatedLabels := labels.drop cut ++ labels.take cut
  let a ← rotatedLabels[0]?
  let b ← rotatedLabels[j]?
  let c ← rotatedLabels[k]?
  let left := (rotatedLabels.drop 1).take (j-1)
  let right := (rotatedLabels.drop (j+1)).take (k-j-1)
  let newLabels := left ++ [c,b,a] ++ right ++ rotatedLabels.drop (k+1)
  let target : { target // MarkovEquivalent source target } :=
    ⟨⟨rotated.val.gaps,rewrote.target⟩,rotated.property.trans rewrote.sound⟩
  BraidDiagramLift.checkEndpoint 0 0 start edited newLabels target

/-- Try cyclic cuts at the three marked crossings, then compare the
checked braid endpoint to the planar triangle move. -/
def replayBraidTriangle (source : Braid) (labels : List Nat) (top bottom middle : Nat) :
    Option (BraidDiagramLift source labels (.triangle top bottom middle) 0 0) := do
  let start ← (braidCode source labels).attach
  let edited ← ((Move.triangle top bottom middle).apply start.val).attach
  let positions ← (triangleLabels start.val top bottom middle).mapM labels.idxOf?
  positions.findSome? (replayTriangleAtCut source labels (.triangle top bottom middle) start edited positions)

end Jones.GaussReidemeister
