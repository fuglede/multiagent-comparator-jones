import Proofs.GaussBraidTriangle
import Proofs.SingletonWidthReduction

/-! A cyclically directed Reidemeister III triangle in a knot braid
runs around an outer column. Its three marked rows are the only
occurrences of the corresponding generator. -/

namespace Jones.GaussReidemeister

open ClosurePermutation CyclicAdjacency

/-- The oriented sides of a triangular face form a directed cycle.
The first side is taken to be the side with matching overpass flags. -/
structure CyclicTriangle (code : Code) (a b c : Nat) where
  first : TrianglePassage code a b
  second : TrianglePassage code b c
  third : TrianglePassage code c a
  turnsAtA : third.finish.over ≠ first.start.over
  turnsAtB : first.finish.over ≠ second.start.over
  turnsAtC : second.finish.over ≠ third.start.over
  cornerAB : turn third.finish false first.start true = turn first.finish false second.start true
  cornerAC : turn third.finish false first.start true = turn second.finish false third.start true
  firstRunsLevel : first.start.over = first.finish.over

private theorem turn_at_column {row : Crossing n × Nat} {column : Nat} {enter exit : Event}
    (arrival : visitAt row column = [enter])
    (depart : visitAt row (swap row.1.index.val column) = [exit])
    (passes : enter.over ≠ exit.over) :
    turn enter false exit true = if column = row.1.index.val then 3 else 1 := by
  have sign := visitAt_positive_eq arrival
  have same := sign.trans (visitAt_positive_eq depart).symm
  rw [turn_forward_switch same passes,visitAt_over_eq arrival,sign]
  by_cases left : column = row.1.index.val <;> cases row.1.sign <;> simp [left]

private theorem same_gap_of_turn {a b : Crossing n} {column : Nat}
    (touchA : touchesColumn a column) (touchB : touchesColumn b column)
    (same : (if column = a.index.val then 3 else 1) = (if column = b.index.val then 3 else 1)) :
    a.index = b.index := by
  apply Fin.ext
  unfold touchesColumn at touchA touchB
  by_cases first : column = a.index.val <;> by_cases second : column = b.index.val <;>
    simp [first,second] at same <;> omega

private theorem cyclic_column_geometry {a b c : Crossing n × Nat} {left middle right : LabeledRows n}
    {code : Code} (arcs : CyclicTriangle code a.2 b.2 c.2)
    (ab : ClearArc a b left arcs.first.start arcs.first.finish)
    (bc : ClearArc b c middle arcs.second.start arcs.second.finish)
    (ca : ClearArc c a right arcs.third.start arcs.third.finish) :
    a.1.index = b.1.index ∧ a.1.index = c.1.index ∧ a.1.sign ≠ b.1.sign ∧
    ∃ column, touchesColumn a.1 column ∧
      ∀ row ∈ left ++ middle ++ right, ¬ touchesColumn row.1 column := by
  have alongB := bc.meetingColumn ab arcs.turnsAtB.symm
  have alongC := (ca.meetingColumn bc arcs.turnsAtC.symm).trans alongB
  have incomingA : visitAt a ab.column = [arcs.third.finish] := alongC ▸ ca.enters
  have leavingB : visitAt b (swap b.1.index.val ab.column) = [arcs.second.start] := alongB ▸ bc.leaves
  have incomingC : visitAt c ab.column = [arcs.second.finish] := alongB ▸ bc.enters
  have leavingC : visitAt c (swap c.1.index.val ab.column) = [arcs.third.start] := alongC ▸ ca.leaves
  have atA := turn_at_column incomingA ab.leaves arcs.turnsAtA
  have atB := turn_at_column ab.enters leavingB arcs.turnsAtB
  have atC := turn_at_column incomingC leavingC arcs.turnsAtC
  have touchA := touches_of_visit incomingA
  have touchB := touches_of_visit ab.enters
  have touchC := touches_of_visit incomingC
  have sameAB := same_gap_of_turn touchA touchB (atA.symm.trans (arcs.cornerAB.trans atB))
  have sameAC := same_gap_of_turn touchA touchC (atA.symm.trans (arcs.cornerAC.trans atC))
  have opposite : a.1.sign ≠ b.1.sign := by
    intro sameSign
    have sameIndex := congrArg Fin.val sameAB
    have level := arcs.firstRunsLevel
    rw [visitAt_over_eq ab.leaves,visitAt_over_eq ab.enters,← sameIndex,← sameSign] at level
    rcases touchA with leftColumn | rightColumn
    · cases s : a.1.sign <;> simp [leftColumn,swap,s] at level
    · cases s : a.1.sign <;> simp [rightColumn,swap,s] at level
  refine ⟨sameAB,sameAC,opposite,ab.column,touchA,?_⟩
  intro row member
  simp only [List.mem_append] at member
  rcases member with (inLeft | inMiddle) | inRight
  · exact ab.clear row inLeft
  · exact alongB ▸ bc.clear row inMiddle
  · exact alongC ▸ ca.clear row inRight

private theorem outer_of_cyclic_column {a b c : Crossing n × Nat} {left middle right : LabeledRows n}
    (knot : IsKnot ⟨n,(a::(left ++ b::(middle ++ c::right))).map Prod.fst⟩)
    (sameAB : a.1.index = b.1.index) (sameAC : a.1.index = c.1.index)
    {column : Nat} (touch : touchesColumn a.1 column)
    (exclusive : ∀ row ∈ left ++ middle ++ right, ¬ touchesColumn row.1 column) :
    (a.1.index.val = 0 ∨ a.1.index.val+1 = n) ∧
      ∀ row ∈ left ++ middle ++ right, row.1.index ≠ a.1.index := by
  have onlyGap (i : Fin n) (incident : column = i.val ∨ column = i.val+1) : i = a.1.index := by
    obtain ⟨letter,inWord,index⟩ := List.mem_map.mp (GeneratorRepetition.generator_mem_of_isKnot _ knot i)
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp inWord
    have seen : touchesColumn row.1 column := by simpa [touchesColumn,index] using incident
    simp only [List.mem_cons,List.mem_append] at inRows
    rcases inRows with rfl | inLeft | rfl | inMiddle | rfl | inRight
    · exact index.symm
    · exact False.elim (exclusive row (by simp [inLeft]) seen)
    · exact index.symm.trans sameAB.symm
    · exact False.elim (exclusive row (by simp [inMiddle]) seen)
    · exact index.symm.trans sameAC.symm
    · exact False.elim (exclusive row (by simp [inRight]) seen)
  have inside := a.1.index.isLt
  have outer : column = 0 ∨ column = n := by
    apply Classical.byContradiction
    intro interior
    have positive : 0 < column := by omega
    have below : column < n := by unfold touchesColumn at touch; omega
    let before : Fin n := ⟨column-1,by omega⟩
    let after : Fin n := ⟨column,below⟩
    have equality := (onlyGap before (.inr (by dsimp [before]; omega))).trans (onlyGap after (.inl rfl)).symm
    have absurd : column-1 = column := congrArg Fin.val equality
    omega
  refine ⟨?_,?_⟩
  · unfold touchesColumn at touch
    omega
  · intro row member same
    exact exclusive row member (by simpa only [touchesColumn,same] using touch)

/-- After a cyclic cut at a marked crossing, the three marked rows are
exactly the occurrences of one outer generator. -/
structure OuterTriangle (source : Braid) (labels : List Nat) (a b c : Nat) where
  first : Crossing source.gaps × Nat
  second : Crossing source.gaps × Nat
  third : Crossing source.gaps × Nat
  left : LabeledRows source.gaps
  middle : LabeledRows source.gaps
  right : LabeledRows source.gaps
  cutFront : LabeledRows source.gaps
  cutBack : LabeledRows source.gaps
  firstLabel : first.2 = a
  secondLabel : second.2 = b
  thirdLabel : third.2 = c
  beforeCut : source.word.zip labels = cutFront ++ cutBack
  afterCut : cutBack ++ cutFront = first::(left ++ second::(middle ++ third::right))
  sameSecond : first.1.index = second.1.index
  sameThird : first.1.index = third.1.index
  opposite : first.1.sign ≠ second.1.sign
  outer : first.1.index.val = 0 ∨ first.1.index.val+1 = source.gaps
  onlyMarked : ∀ row ∈ left ++ middle ++ right, row.1.index ≠ first.1.index

private theorem finish_cycle {source : Braid} {labels : List Nat} {code : Code}
    {a b c : Nat} {first second third : Crossing source.gaps × Nat}
    {left middle right cutFront cutBack : LabeledRows source.gaps}
    (firstLabel : first.2 = a) (secondLabel : second.2 = b) (thirdLabel : third.2 = c)
    (arcs : CyclicTriangle code first.2 second.2 third.2)
    (ab : ClearArc first second left arcs.first.start arcs.first.finish)
    (bc : ClearArc second third middle arcs.second.start arcs.second.finish)
    (ca : ClearArc third first right arcs.third.start arcs.third.finish)
    (read : braidCode source labels = some code)
    (beforeCut : source.word.zip labels = cutFront ++ cutBack)
    (afterCut : cutBack ++ cutFront = first::(left ++ second::(middle ++ third::right))) :
    Nonempty (OuterTriangle source labels a b c) := by
  have ⟨len,_,knot⟩ := (braidCode_isSome_iff source labels).mp (by simp [read])
  have listed : (source.word.zip labels).map Prod.fst = source.word := List.map_fst_zip (Nat.le_of_eq len)
  have cycle := MarkovEquivalent.step (.cycle (cutFront.map Prod.fst) (cutBack.map Prod.fst))
  have moved : MarkovEquivalent source ⟨source.gaps,(first::(left ++ second::(middle ++ third::right))).map Prod.fst⟩ := by
    cases source
    simpa only [← List.map_append,← beforeCut,listed,afterCut] using cycle
  obtain ⟨sameAB,sameAC,opposite,column,touch,exclusive⟩ := cyclic_column_geometry arcs ab bc ca
  have ⟨outer,onlyMarked⟩ := outer_of_cyclic_column (SingletonCut.isKnot_of_markov moved knot)
    sameAB sameAC touch exclusive
  exact ⟨⟨first,second,third,left,middle,right,cutFront,cutBack,firstLabel,secondLabel,thirdLabel,
    beforeCut,afterCut,sameAB,sameAC,opposite,outer,onlyMarked⟩⟩

private theorem mem_finish {code : Code} {e f : Event} (member : (e,f) ∈ cyclicPairs code) : f ∈ code :=
  (List.mem_append.mp (List.of_mem_zip member).2).elim List.mem_of_mem_drop List.mem_of_mem_take

/-- A directed triangular face in the Gauss code of a knot braid
forces an outer generator with exactly three marked occurrences. -/
theorem braidCode_cyclic_triangle_outer {source : Braid} {labels : List Nat} {code : Code}
    {a b c : Nat} (read : braidCode source labels = some code) (arcs : CyclicTriangle code a b c)
    (distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    Nonempty (OuterTriangle source labels a b c) := by
  obtain ⟨first,inA,labelA,_⟩ := braidCode_visit_row read (List.of_mem_zip arcs.first.adjacent).1
  obtain ⟨second,inB,labelB,_⟩ := braidCode_visit_row read (mem_finish arcs.first.adjacent)
  obtain ⟨third,inC,labelC,_⟩ := braidCode_visit_row read (mem_finish arcs.second.adjacent)
  have firstLabel := labelA.symm.trans arcs.first.startLabel
  have secondLabel := labelB.symm.trans arcs.first.finishLabel
  have thirdLabel := labelC.symm.trans arcs.second.finishLabel
  have oriented : CyclicTriangle code first.2 second.2 third.2 := by rwa [firstLabel,secondLabel,thirdLabel]
  have ab : first ≠ second := fun eq => distinct.1 (firstLabel.symm.trans ((congrArg Prod.snd eq).trans secondLabel))
  have ac : first ≠ third := fun eq => distinct.2.1 (firstLabel.symm.trans ((congrArg Prod.snd eq).trans thirdLabel))
  have bc : second ≠ third := fun eq => distinct.2.2 (secondLabel.symm.trans ((congrArg Prod.snd eq).trans thirdLabel))
  have order := braidCode_passage_pair_rowOrder read oriented.first oriented.second oriented.turnsAtB inA inB inC ab ac bc
  cases order with
  | first front left middle back shape =>
    obtain ⟨ab⟩ := oriented.first.of_ordered read shape
    obtain ⟨bc⟩ := oriented.second.of_ordered (front := front ++ first::left) read
      (by simpa only [List.append_assoc,List.cons_append] using shape)
    obtain ⟨ca⟩ := oriented.third.of_wrapped (middle := left ++ second::middle) read
      (by simpa only [List.append_assoc,List.cons_append] using shape)
    have original : source.word.zip labels = front ++ (first::(left ++ second::(middle ++ third::back))) := shape
    have rotated : (first::(left ++ second::(middle ++ third::back))) ++ front =
        first::(left ++ second::(middle ++ third::(back ++ front))) := by simp [List.append_assoc]
    exact finish_cycle firstLabel secondLabel thirdLabel oriented ab bc ca read original rotated
  | second front middle right back shape =>
    obtain ⟨ab⟩ := oriented.first.of_wrapped (middle := middle ++ third::right) read
      (by simpa only [List.append_assoc,List.cons_append] using shape)
    obtain ⟨bc⟩ := oriented.second.of_ordered read shape
    obtain ⟨ca⟩ := oriented.third.of_ordered (front := front ++ second::middle) read
      (by simpa only [List.append_assoc,List.cons_append] using shape)
    have original : source.word.zip labels = (front ++ second::(middle ++ third::right)) ++ (first::back) := by
      simpa only [List.append_assoc,List.cons_append] using shape
    have rotated : (first::back) ++ (front ++ second::(middle ++ third::right)) =
        first::((back ++ front) ++ second::(middle ++ third::right)) := by simp [List.append_assoc]
    exact finish_cycle firstLabel secondLabel thirdLabel oriented ab bc ca read original rotated
  | third front right left back shape =>
    obtain ⟨ab⟩ := oriented.first.of_ordered (front := front ++ third::right) read
      (by simpa only [List.append_assoc,List.cons_append] using shape)
    obtain ⟨bc⟩ := oriented.second.of_wrapped (middle := right ++ first::left) read
      (by simpa only [List.append_assoc,List.cons_append] using shape)
    obtain ⟨ca⟩ := oriented.third.of_ordered read shape
    have original : source.word.zip labels = (front ++ third::right) ++ (first::(left ++ second::back)) := by
      simpa only [List.append_assoc,List.cons_append] using shape
    have rotated : (first::(left ++ second::back)) ++ (front ++ third::right) =
        first::(left ++ second::((back ++ front) ++ third::right)) := by simp [List.append_assoc]
    exact finish_cycle firstLabel secondLabel thirdLabel oriented ab bc ca read original rotated

/-- The gap of the three highlighted rows occurs exactly three times
in the original braid. -/
theorem OuterTriangle.count {source : Braid} {labels : List Nat} {a b c : Nat}
    (triangle : OuterTriangle source labels a b c) (size : source.word.length = labels.length) :
    (source.word.map Crossing.index).count triangle.first.1.index = 3 := by
  let i := triangle.first.1.index
  let key := Crossing.index ∘ (Prod.fst : Crossing source.gaps × Nat → Crossing source.gaps)
  have noRest : i ∉ (triangle.left ++ triangle.middle ++ triangle.right).map key := by
    intro member
    obtain ⟨row,inRows,same⟩ := List.mem_map.mp member
    exact triangle.onlyMarked row inRows same
  have none := List.count_eq_zero_of_not_mem noRest
  have reordered := congrArg (fun rows : LabeledRows source.gaps => (rows.map key).count i) triangle.afterCut
  have before := congrArg (fun rows : LabeledRows source.gaps => (rows.map key).count i) triangle.beforeCut
  have read : ((source.word.zip labels).map key) = source.word.map Crossing.index := by
    rw [← List.map_map,List.map_fst_zip (Nat.le_of_eq size)]
  change ((source.word.zip labels).map key).count i = _ at before
  rw [read] at before
  simp only [List.map_append,List.map_cons,List.count_append,List.count_cons, key,Function.comp_apply,
    ← triangle.sameSecond,← triangle.sameThird,i,beq_self_eq_true,ite_true] at reordered before none
  omega

private theorem trim_outer_triple (first second third : Crossing n) (left middle right : BraidWord n)
    (same : first.index = second.index) (opposite : first.sign ≠ second.sign)
    (unique : ∀ d ∈ left ++ middle ++ right, d.index ≠ third.index)
    (clear : ∀ d ∈ left, first.index.val+1 < d.index.val ∨ d.index.val+1 < first.index.val) :
    let source : Braid := ⟨n,first::(left ++ second::(middle ++ third::right))⟩
    ∃ target : Braid, target.gaps+1 = n ∧ target.word.length+3 = source.word.length ∧
      MarkovEquivalent source target := by
  dsimp only
  have sign : second.sign = first.sign.flip := by
    cases s : first.sign <;> cases t : second.sign <;> simp [s,t,Sign.flip] at opposite ⊢
  have inverse : (⟨first.index,first.sign.flip⟩ : Crossing n) = second := by rw [same,← sign]
  have cancel := (BraidWindowReplay.cancelDistant first left clear).context [] (middle ++ third::right)
  have cancelled : MarkovEquivalent ⟨n,first::(left ++ second::(middle ++ third::right))⟩
      ⟨n,(left ++ middle) ++ third::right⟩ := by
    simpa only [inverse,List.nil_append,List.append_assoc,List.cons_append] using cancel.markov
  have last : ∀ d ∈ right ++ (left ++ middle), d.index.val ≠ third.index.val := by
    intro d member equal
    exact unique d (by simpa only [List.mem_append,or_assoc,or_comm,or_left_comm] using member) (Fin.ext equal)
  obtain ⟨target,width,length,markov⟩ := SingletonCut.collapse_singleton (left ++ middle) right third last
  refine ⟨target,width,?_,cancelled.trans markov⟩
  simp only [List.length_append,List.length_cons] at length ⊢
  omega

/-- Cancel the first two crossings of a cyclic triangle when their
interval is distant, then destabilize at the third. -/
theorem OuterTriangle.trim_if_first_clear {source : Braid} {labels : List Nat} {a b c : Nat}
    (triangle : OuterTriangle source labels a b c) (size : source.word.length = labels.length)
    (clear : ∀ row ∈ triangle.left, triangle.first.1.index.val+1 < row.1.index.val ∨
      row.1.index.val+1 < triangle.first.1.index.val) :
    ∃ target : Braid, target.gaps+1 = source.gaps ∧ target.word.length+3 = source.word.length ∧
      MarkovEquivalent source target := by
  have listed : (source.word.zip labels).map Prod.fst = source.word := List.map_fst_zip (Nat.le_of_eq size)
  have cycle := MarkovEquivalent.step (.cycle (triangle.cutFront.map Prod.fst) (triangle.cutBack.map Prod.fst))
  have before := triangle.beforeCut
  have after := triangle.afterCut
  have rotated : MarkovEquivalent source ⟨source.gaps,
      (triangle.first::(triangle.left ++ triangle.second::(triangle.middle ++ triangle.third::triangle.right))).map Prod.fst⟩ := by
    cases source
    simpa only [← List.map_append,← before,listed,after] using cycle
  have moved : MarkovEquivalent source ⟨source.gaps,triangle.first.1 ::
      (triangle.left.map Prod.fst ++ triangle.second.1 ::
        (triangle.middle.map Prod.fst ++ triangle.third.1 :: triangle.right.map Prod.fst))⟩ := by
    simpa only [List.map_append,List.map_cons] using rotated
  have unique : ∀ letter ∈ triangle.left.map Prod.fst ++ triangle.middle.map Prod.fst ++ triangle.right.map Prod.fst,
      letter.index ≠ triangle.third.1.index := by
    intro letter member same
    rw [← List.map_append,← List.map_append] at member
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp member
    exact triangle.onlyMarked row inRows (same.trans triangle.sameThird.symm)
  obtain ⟨target,width,length,markov⟩ := trim_outer_triple triangle.first.1 triangle.second.1 triangle.third.1
    (triangle.left.map Prod.fst) (triangle.middle.map Prod.fst) (triangle.right.map Prod.fst)
    triangle.sameSecond triangle.opposite unique (fun letter member => by
      obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp member
      exact clear row inRows)
  have oldLength := congrArg List.length before
  have newLength := congrArg List.length after
  rw [← List.length_map Prod.fst,listed] at oldLength
  simp only [List.length_append,List.length_cons,List.length_map] at oldLength newLength length
  exact ⟨target,width,by omega,moved.trans markov⟩

/-- At minimum braid width the cyclic interval of a level side
contains a crossing on the generator next to the outer triple. -/
theorem OuterTriangle.neighbor_mem_of_minimal {source : Braid} {labels : List Nat} {a b c : Nat}
    (triangle : OuterTriangle source labels a b c) (size : source.word.length = labels.length)
    (minimal : ∀ target : Braid, MarkovEquivalent source target → source.gaps ≤ target.gaps)
    (neighbor : Fin source.gaps)
    (adjacent : neighbor.val+1 = triangle.first.1.index.val ∨ triangle.first.1.index.val+1 = neighbor.val) :
    neighbor ∈ triangle.left.map (fun row => row.1.index) := by
  apply Classical.byContradiction
  intro absent
  have clear (row) (mem : row ∈ triangle.left) :
      triangle.first.1.index.val+1 < row.1.index.val ∨ row.1.index.val+1 < triangle.first.1.index.val := by
    have outer := triangle.outer
    have inside := row.1.index.isLt
    have different := triangle.onlyMarked row (by simp [mem])
    have notEdge : row.1.index.val ≠ triangle.first.1.index.val := fun same => different (Fin.ext same)
    have notNeighbor : row.1.index.val ≠ neighbor.val := fun same =>
      absent (List.mem_map.mpr ⟨row,mem,Fin.ext same⟩)
    omega
  obtain ⟨target,width,_,move⟩ := triangle.trim_if_first_clear size clear
  have impossible := minimal target move
  omega

/-- The extra occurrence at the marked gap raises the crossing-count
lower bound in a minimum-width representative. -/
theorem braidCode_cyclic_triangle_length_of_minimal {source : Braid} {labels : List Nat} {code : Code}
    {a b c : Nat} (read : braidCode source labels = some code) (arcs : CyclicTriangle code a b c)
    (distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (minimal : ∀ target : Braid, MarkovEquivalent source target → source.gaps ≤ target.gaps) :
    2*source.gaps+2-source.gaps%2 ≤ source.word.length := by
  obtain ⟨triangle⟩ := braidCode_cyclic_triangle_outer read arcs distinct
  have ⟨size,_,knot⟩ := (braidCode_isSome_iff source labels).mp (by simp [read])
  have occurrence := triangle.count size
  have ⟨residual,length,counts⟩ := GeneratorRepetition.extra_indices_after_two source knot
    (SingletonCut.no_singletons_of_minimal_width source minimal)
  rw [counts triangle.first.1.index] at occurrence
  have fit := List.count_le_length (a := triangle.first.1.index) (l := residual)
  have parity := ClosurePermutation.word_length_parity_of_isKnot source knot
  omega

/-- The oriented data read from a checked cyclic triangle. -/
structure CheckedCyclicTriangle (code : Code) where
  a : Nat
  b : Nat
  c : Nat
  distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c
  sides : CyclicTriangle code a b c

private def cycleSide (code : Code) (pos : Nat) :
    Option { pair // pair ∈ cyclicPairs code } := do
  let pair ← ((cyclicPairs code)[pos]?).attach
  return ⟨pair.val,List.mem_of_getElem? pair.property⟩

private def joinCycle (code : Code) (first second third : { pair // pair ∈ cyclicPairs code }) :
    Option (CheckedCyclicTriangle code) :=
  let a := first.val.1
  let b := first.val.2
  let d := second.val.1
  let c := second.val.2
  let e := third.val.1
  let f := third.val.2
  if valid : a.crossing ≠ b.crossing ∧ a.crossing ≠ c.crossing ∧ b.crossing ≠ c.crossing ∧
      d.crossing = b.crossing ∧ e.crossing = c.crossing ∧ f.crossing = a.crossing ∧
      f.over ≠ a.over ∧ b.over ≠ d.over ∧ c.over ≠ e.over ∧
      turn f false a true = turn b false d true ∧ turn f false a true = turn c false e true ∧
      a.over = b.over then
    let ⟨ab,ac,bc,atD,atE,atF,atA,atB,atC,cornerAB,cornerAC,level⟩ := valid
    some ⟨a.crossing,b.crossing,c.crossing,⟨ab,ac,bc⟩,
      ⟨⟨a,b,first.property,rfl,rfl⟩,⟨d,c,second.property,atD,rfl⟩,⟨e,f,third.property,atE,atF⟩,
        atA,atB,atC,cornerAB,cornerAC,level⟩⟩
  else none

/-- Read the cyclic sides directly from the three planar move positions. -/
def readCyclicTriangle (code : Code) (top bottom middle : Nat) : Option (CheckedCyclicTriangle code) := do
  let _ ← (Move.triangle top bottom middle).apply code
  let first ← cycleSide code top
  let second ← cycleSide code bottom
  let third ← cycleSide code middle
  joinCycle code first second third <|> joinCycle code first third second

/-- Result of cancelling an outer pair and destabilizing the remaining
outer crossing. -/
structure CyclicTriangleTrim (source : Braid) where
  target : Braid
  width : target.gaps+1 = source.gaps
  length : target.word.length+3 = source.word.length
  markov : MarkovEquivalent source target

/-- A cyclic-triangle trim with at most two crossings of excess
reduces the knot to a braid of minimum possible crossing count. -/
theorem CyclicTriangleTrim.isUnknot_of_excess_le_two {source : Braid} (trim : CyclicTriangleTrim source)
    (knot : IsKnot source) (short : source.word.length ≤ source.gaps+2) : IsUnknot source := by
  have width := trim.width
  have length := trim.length
  have afterKnot := SingletonCut.isKnot_of_markov trim.markov knot
  obtain ⟨small,move,_,_,bound,excess,_⟩ := SingletonCut.reduce_width_by_excess trim.target afterKnot
  have trivial : small.gaps = 0 := by omega
  have unknotted : IsUnknot small := by
    obtain ⟨n,word⟩ := small
    change n = 0 at trivial
    subst n
    cases word with
    | nil => exact .refl _
    | cons crossing _ => exact Fin.elim0 crossing.index
  exact trim.markov.trans (move.trans unknotted)

private def trimCycleAtCut (source : Braid) (first second third : Nat) :
    Option (CyclicTriangleTrim source) := do
  let outer ← source.word[first]?
  let middle := (second+source.word.length-first)%source.word.length
  let last := (third+source.word.length-first)%source.word.length
  if 0 < middle ∧ middle < last then
    let pair ← BraidMarkovReplay.applyEdit source (.fixed source.gaps [.cycle first,.cancel 0 (middle-1)])
    let trim ← BraidMarkovReplay.applyEdit pair.val (.trim (last-2) (outer.index.val == 0))
    if sizes : trim.val.gaps+1 = source.gaps ∧ trim.val.word.length+3 = source.word.length then
      some ⟨trim.val,sizes.1,sizes.2,pair.property.trans trim.property⟩
    else none
  else none

/-- Try cancelling one of the opposite outer pairs of a checked cyclic
triangle, followed by destabilization at its remaining crossing. -/
def replayBraidCyclicTriangleTrim (source : Braid) (labels : List Nat) (top bottom middle : Nat) :
    Option (CyclicTriangleTrim source) := do
  let code ← braidCode source labels
  let triangle ← readCyclicTriangle code top bottom middle
  let a ← labels.idxOf? triangle.a
  let b ← labels.idxOf? triangle.b
  let c ← labels.idxOf? triangle.c
  trimCycleAtCut source a b c <|> trimCycleAtCut source b c a <|> trimCycleAtCut source c a b

end Jones.GaussReidemeister
