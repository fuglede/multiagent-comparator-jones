import Proofs.BraidWindowReplay
import Proofs.BraidMarkovReplay
import Proofs.SingletonWidthReduction

/-! Width reduction at an opposite pair of outer crossings. If one
intervening block has exactly one crossing on the neighboring gap,
conjugation changes the outer pair to a singleton generator. -/

namespace Jones.BraidOuterPairReduction

open SignedArtin SignedBraidStairs

local infix:50 " ≈ₐ " => Equivalent

private theorem distant_of_other_gap {edge neighbor other : Fin n}
    (outer : edge.val = 0 ∨ edge.val+1 = n)
    (adjacent : neighbor.val+1 = edge.val ∨ edge.val+1 = neighbor.val)
    (differentEdge : other ≠ edge) (differentNeighbor : other ≠ neighbor) :
    edge.val+1 < other.val ∨ other.val+1 < edge.val := by
  have above : other.val < n := other.isLt
  have neEdge : other.val ≠ edge.val := fun same => differentEdge (Fin.ext same)
  have neNeighbor : other.val ≠ neighbor.val := fun same => differentNeighbor (Fin.ext same)
  omega

private theorem transfer_outer_pair (left right : BraidWord n) (edge : Fin n)
    (neighbor : Crossing n) (s : Sign)
    (adjacent : neighbor.index.val+1 = edge.val ∨ edge.val+1 = neighbor.index.val)
    (farLeft : ∀ c ∈ left, edge.val+1 < c.index.val ∨ c.index.val+1 < edge.val)
    (farRight : ∀ c ∈ right, edge.val+1 < c.index.val ∨ c.index.val+1 < edge.val) :
    [⟨edge,s⟩] ++ left ++ [neighbor] ++ right ++ [⟨edge,s.flip⟩] ≈ₐ
    left ++ [⟨neighbor.index,s.flip⟩, ⟨edge,neighbor.sign⟩, ⟨neighbor.index,s⟩] ++ right := by
  let first : Crossing n := ⟨edge,s⟩
  let last : Crossing n := ⟨edge,s.flip⟩
  have commuteBefore := (commute_words [first] left (by
    intro c inSingle d inLeft
    obtain rfl := List.mem_singleton.mp inSingle
    exact farLeft d inLeft)).context [] ([neighbor] ++ right ++ [last])
  have commuteAfter := (commute_words right [last] (by
    intro c inRight d inSingle
    obtain rfl := List.mem_singleton.mp inSingle
    exact (farRight c inRight).symm)).context (left ++ [first,neighbor]) []
  have conjugate := (conjugate_signed_adjacent neighbor.index edge s neighbor.sign adjacent).context left right
  have eta : (⟨neighbor.index,neighbor.sign⟩ : Crossing n) = neighbor := rfl
  calc
    _ ≈ₐ left ++ [first,neighbor] ++ right ++ [last] := by
      simpa only [first,List.nil_append,List.append_assoc,List.singleton_append,List.cons_append] using commuteBefore
    _ ≈ₐ left ++ [first,neighbor,last] ++ right := by
      simpa only [List.append_nil,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using commuteAfter
    _ ≈ₐ _ := by simpa only [eta,first,last] using conjugate

private theorem trim_between (middle back : BraidWord n) (edge neighbor : Fin n) (s : Sign)
    (outer : edge.val = 0 ∨ edge.val+1 = n)
    (adjacent : neighbor.val+1 = edge.val ∨ edge.val+1 = neighbor.val)
    (unique : ∀ c ∈ middle ++ back, c.index ≠ edge)
    (once : (middle.map Crossing.index).count neighbor = 1) :
    ∃ target : Braid, target.gaps+1 = n ∧ target.word.length+1 = middle.length+back.length+2 ∧
      MarkovEquivalent ⟨n,[⟨edge,s⟩] ++ middle ++ [⟨edge,s.flip⟩] ++ back⟩ target := by
  obtain ⟨left,c,right,rfl,marked,noOther⟩ := GeneratorCut.split_of_count_one middle neighbor once
  have apart : ∀ d ∈ right ++ left, edge.val+1 < d.index.val ∨ d.index.val+1 < edge.val := by
    intro d member
    have inMiddle : d ∈ left ++ c::right := by
      rcases List.mem_append.mp member with after | before
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
      · exact List.mem_append_left _ before
    exact distant_of_other_gap outer adjacent (unique d (List.mem_append_left _ inMiddle))
      (fun same => noOther d member (congrArg Fin.val (same.trans marked.symm)))
  let trim : Crossing n := ⟨edge,c.sign⟩
  let front := left ++ [⟨c.index,s.flip⟩]
  let finish := ⟨c.index,s⟩ :: (right ++ back)
  have move := (transfer_outer_pair left right edge c s (by simpa only [marked] using adjacent)
    (fun d hd => apart d (List.mem_append_right _ hd))
    (fun d hd => apart d (List.mem_append_left _ hd))).context [] back
  have first : MarkovEquivalent ⟨n,[⟨edge,s⟩] ++ (left ++ c::right) ++ [⟨edge,s.flip⟩] ++ back⟩
      ⟨n,front ++ trim::finish⟩ := by
    simpa only [front,trim,finish,List.nil_append,List.append_assoc,List.singleton_append,List.cons_append]
      using move.markov
  have singleton : ∀ d ∈ finish ++ front, d.index.val ≠ trim.index.val := by
    intro d mem same
    have eq : d.index = edge := Fin.ext same
    have different : c.index ≠ edge := fun e => by
      have indices := congrArg Fin.val (marked.symm.trans e)
      omega
    simp only [finish,front,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (rfl | late | atBack) | early | rfl
    · exact different eq
    · exact unique d (by simp [late]) eq
    · exact unique d (by simp [atBack]) eq
    · exact unique d (by simp [early]) eq
    · exact different eq
  obtain ⟨target,width,length,markov⟩ := SingletonCut.collapse_singleton front finish trim singleton
  refine ⟨target,width,?_,first.trans markov⟩
  simp only [front,finish,List.length_cons,List.length_append,List.length_nil] at length ⊢
  omega

private theorem cycle_outer_pair (front middle back : BraidWord n) (edge : Fin n) (s : Sign) :
    let source : Braid := ⟨n,front ++ ⟨edge,s⟩ :: (middle ++ ⟨edge,s.flip⟩ :: back)⟩
    MarkovEquivalent source ⟨n,[⟨edge,s⟩] ++ middle ++ [⟨edge,s.flip⟩] ++ (back ++ front)⟩ ∧
    MarkovEquivalent source ⟨n,[⟨edge,s.flip⟩] ++ (back ++ front) ++ [⟨edge,s.flip.flip⟩] ++ middle⟩ := by
  dsimp only
  let first : Crossing n := ⟨edge,s⟩
  let last : Crossing n := ⟨edge,s.flip⟩
  have involution : s.flip.flip = s := by cases s <;> rfl
  constructor
  · simpa only [first,last,List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using
      MarkovEquivalent.step (.cycle front (first::(middle ++ last::back)))
  · simpa only [first,last,involution,List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using
      MarkovEquivalent.step (.cycle (front ++ first::middle) (last::back))

/-- Two inverse occurrences of an outer generator admit a width reduction
when exactly one neighbor crossing occurs in either cyclic interval. -/
theorem trim_of_neighbor_once (front middle back : BraidWord n) (edge neighbor : Fin n) (s : Sign)
    (outer : edge.val = 0 ∨ edge.val+1 = n)
    (adjacent : neighbor.val+1 = edge.val ∨ edge.val+1 = neighbor.val)
    (unique : ∀ c ∈ front ++ middle ++ back, c.index ≠ edge)
    (once : (middle.map Crossing.index).count neighbor = 1 ∨
      ((back ++ front).map Crossing.index).count neighbor = 1) :
    let source : Braid := ⟨n,front ++ ⟨edge,s⟩ :: (middle ++ ⟨edge,s.flip⟩ :: back)⟩
    ∃ target : Braid, target.gaps+1 = n ∧ target.word.length+1 = source.word.length ∧
      MarkovEquivalent source target := by
  dsimp only
  have ⟨cycleInside,cycleOutside⟩ := cycle_outer_pair front middle back edge s
  rcases once with inside | outside
  · have unique' : ∀ c ∈ middle ++ (back ++ front), c.index ≠ edge := fun c h =>
      unique c (by simpa only [List.mem_append,or_assoc,or_comm,or_left_comm] using h)
    obtain ⟨target,width,length,markov⟩ := trim_between middle (back ++ front) edge neighbor s outer adjacent unique' inside
    refine ⟨target,width,?_,cycleInside.trans markov⟩
    simp only [List.length_cons,List.length_append] at length ⊢
    omega
  · have unique' : ∀ c ∈ (back ++ front) ++ middle, c.index ≠ edge := fun c h =>
      unique c (by simpa only [List.mem_append,or_assoc,or_comm,or_left_comm] using h)
    obtain ⟨target,width,length,markov⟩ := trim_between (back ++ front) middle edge neighbor s.flip outer adjacent unique' outside
    refine ⟨target,width,?_,cycleOutside.trans markov⟩
    simp only [List.length_cons,List.length_append] at length ⊢
    omega

private theorem neighbor_present_between (middle back : BraidWord n) (edge neighbor : Fin n) (s : Sign)
    (outer : edge.val = 0 ∨ edge.val+1 = n)
    (adjacent : neighbor.val+1 = edge.val ∨ edge.val+1 = neighbor.val)
    (unique : ∀ c ∈ middle ++ back, c.index ≠ edge)
    (knot : IsKnot ⟨n,[⟨edge,s⟩] ++ middle ++ [⟨edge,s.flip⟩] ++ back⟩) :
    0 < (middle.map Crossing.index).count neighbor := by
  apply List.count_pos_iff.mpr
  apply Classical.byContradiction
  intro absent
  have distant : ∀ c ∈ middle, edge.val+1 < c.index.val ∨ c.index.val+1 < edge.val := by
    intro c member
    refine distant_of_other_gap outer adjacent (unique c (List.mem_append_left _ member)) ?_
    intro same
    exact absent (List.mem_map.mpr ⟨c,member,same⟩)
  have change := (BraidWindowReplay.cancelDistant (⟨edge,s⟩ : Crossing n) middle distant).context [] back
  have markov : MarkovEquivalent ⟨n,[⟨edge,s⟩] ++ middle ++ [⟨edge,s.flip⟩] ++ back⟩ ⟨n,middle ++ back⟩ := by
    simpa only [List.nil_append,List.singleton_append] using change.markov
  have targetKnot := SingletonCut.isKnot_of_markov markov knot
  obtain ⟨c,member,same⟩ := List.mem_map.mp (GeneratorRepetition.generator_mem_of_isKnot _ targetKnot edge)
  exact unique c member same

/-- Each cyclic interval of an opposite outer pair in a knot braid has
at least one crossing on the neighboring generator. -/
theorem neighbor_present_in_both_intervals (front middle back : BraidWord n) (edge neighbor : Fin n) (s : Sign)
    (outer : edge.val = 0 ∨ edge.val+1 = n)
    (adjacent : neighbor.val+1 = edge.val ∨ edge.val+1 = neighbor.val)
    (unique : ∀ c ∈ front ++ middle ++ back, c.index ≠ edge)
    (knot : IsKnot ⟨n,front ++ ⟨edge,s⟩ :: (middle ++ ⟨edge,s.flip⟩ :: back)⟩) :
    0 < (middle.map Crossing.index).count neighbor ∧
      0 < ((back ++ front).map Crossing.index).count neighbor := by
  have ⟨inside,outside⟩ := cycle_outer_pair front middle back edge s
  exact ⟨neighbor_present_between middle (back ++ front) edge neighbor s outer adjacent
      (fun c h => unique c (by simpa only [List.mem_append,or_assoc,or_comm,or_left_comm] using h))
      (SingletonCut.isKnot_of_markov inside knot),
    neighbor_present_between (back ++ front) middle edge neighbor s.flip outer adjacent
      (fun c h => unique c (by simpa only [List.mem_append,or_assoc,or_comm,or_left_comm] using h))
      (SingletonCut.isKnot_of_markov outside knot)⟩

/-- A knot braid with exactly two opposite crossings at one gap must
have at least two gaps. -/
theorem gaps_ge_two (front middle back : BraidWord n) (edge : Fin n) (s : Sign)
    (unique : ∀ c ∈ front ++ middle ++ back, c.index ≠ edge)
    (knot : IsKnot ⟨n,front ++ ⟨edge,s⟩ :: (middle ++ ⟨edge,s.flip⟩ :: back)⟩) :
    2 ≤ n := by
  apply Classical.byContradiction
  intro small
  have empty (w : BraidWord n) (absent : ∀ c ∈ w, c.index ≠ edge) : w = [] := by
    cases w with
    | nil => rfl
    | cons c tail =>
      have cFit := c.index.isLt
      have edgeFit := edge.isLt
      exact False.elim (absent c List.mem_cons_self (Fin.ext (by omega)))
  have frontNil := empty front (fun c h => unique c (by simp [h]))
  have middleNil := empty middle (fun c h => unique c (by simp [h]))
  have backNil := empty back (fun c h => unique c (by simp [h]))
  have cancel : MarkovEquivalent ⟨n,[⟨edge,s⟩,⟨edge,s.flip⟩]⟩ ⟨n,[]⟩ :=
    .step (.artin (.cancel edge s))
  have before : IsKnot ⟨n,[⟨edge,s⟩,⟨edge,s.flip⟩]⟩ := by simpa [frontNil,middleNil,backNil] using knot
  have targetKnot := SingletonCut.isKnot_of_markov cancel before
  simpa using GeneratorRepetition.generator_mem_of_isKnot _ targetKnot edge

/-- At minimum braid width, both intervals of an opposite outer pair
contain at least two uses of the neighboring generator. -/
theorem neighbor_counts_of_minimal (front middle back : BraidWord n) (edge neighbor : Fin n) (s : Sign)
    (outer : edge.val = 0 ∨ edge.val+1 = n)
    (adjacent : neighbor.val+1 = edge.val ∨ edge.val+1 = neighbor.val)
    (unique : ∀ c ∈ front ++ middle ++ back, c.index ≠ edge)
    (knot : IsKnot ⟨n,front ++ ⟨edge,s⟩ :: (middle ++ ⟨edge,s.flip⟩ :: back)⟩)
    (minimal : ∀ target : Braid,
      MarkovEquivalent ⟨n,front ++ ⟨edge,s⟩ :: (middle ++ ⟨edge,s.flip⟩ :: back)⟩ target → n ≤ target.gaps) :
    2 ≤ (middle.map Crossing.index).count neighbor ∧
      2 ≤ ((back ++ front).map Crossing.index).count neighbor := by
  have ⟨inside,outside⟩ := neighbor_present_in_both_intervals front middle back edge neighbor s outer adjacent unique knot
  have cannotTrim : ¬ ((middle.map Crossing.index).count neighbor = 1 ∨
      ((back ++ front).map Crossing.index).count neighbor = 1) := by
    intro once
    obtain ⟨target,width,_,markov⟩ := trim_of_neighbor_once front middle back edge neighbor s outer adjacent unique once
    have lower := minimal target markov
    omega
  omega

/-- The result of removing one strand and one crossing by Markov moves. -/
structure Trimmed (source : Braid) where
  target : Braid
  width : target.gaps+1 = source.gaps
  length : target.word.length+1 = source.word.length
  markov : MarkovEquivalent source target

private abbrev distant (edge : Fin n) (c : Crossing n) : Prop :=
  edge.val+1 < c.index.val ∨ c.index.val+1 < edge.val

private theorem markov_of_word {source : Braid} {before after : BraidWord source.gaps}
    (shape : source.word = before) (move : Equivalent before after) :
    MarkovEquivalent source ⟨source.gaps,after⟩ := by
  obtain ⟨width,word⟩ := source
  change word = before at shape
  rw [shape]
  exact move.markov

private def trimFromCut (source : Braid) (start other : Nat) : Option (Trimmed source) := do
  let rotated ← BraidMarkovReplay.applyEdit source (.fixed source.gaps [.cycle start])
  let edge ← rotated.val.word.head?
  let offset := (other+source.word.length-start)%source.word.length
  let middle := (rotated.val.word.drop 1).take (offset-1)
  let back := rotated.val.word.drop (offset+1)
  let neighborIndex := if edge.index.val = 0 then 1 else edge.index.val-1
  let pos ← (middle.map fun c => c.index.val).idxOf? neighborIndex
  let neighbor ← middle[pos]?
  let left := middle.take pos
  let right := middle.drop (pos+1)
  if shape : rotated.val.word = [edge] ++ left ++ [neighbor] ++ right ++
      [⟨edge.index,edge.sign.flip⟩] ++ back then
    if adjacent : neighbor.index.val+1 = edge.index.val ∨ edge.index.val+1 = neighbor.index.val then
      if far : (left.all fun c => decide (distant edge.index c)) = true ∧
          (right.all fun c => decide (distant edge.index c)) = true then
        let changed : Braid := ⟨rotated.val.gaps,
          left ++ [⟨neighbor.index,edge.sign.flip⟩,⟨edge.index,neighbor.sign⟩,⟨neighbor.index,edge.sign⟩] ++
            right ++ back⟩
        have transfer := (transfer_outer_pair left right edge.index neighbor edge.sign adjacent
          (fun c h => of_decide_eq_true (List.all_eq_true.mp far.1 c h))
          (fun c h => of_decide_eq_true (List.all_eq_true.mp far.2 c h))).context [] back
        have moved : MarkovEquivalent rotated.val changed :=
          markov_of_word shape (by simpa only [List.nil_append] using transfer)
        let trimmed ← BraidMarkovReplay.applyEdit changed (.trim (left.length+1) (edge.index.val == 0))
        if sizes : trimmed.val.gaps+1 = source.gaps ∧ trimmed.val.word.length+1 = source.word.length then
          some ⟨trimmed.val,sizes.1,sizes.2,rotated.property.trans (moved.trans trimmed.property)⟩
        else none
      else none
    else none
  else none

/-- Try both cyclic intervals of an outer pair for a width reduction. -/
def trimAt (source : Braid) (first second : Nat) : Option (Trimmed source) :=
  trimFromCut source first second <|> trimFromCut source second first

end Jones.BraidOuterPairReduction
