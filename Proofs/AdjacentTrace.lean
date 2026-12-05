import Proofs.OverlapPartition

/-!
# Cyclic order of adjacent doubled generators

The projection to a pair of adjacent indices remembers their relative
order. For two occurrences at each index, the pair either alternates
or can be separated by rotating the full word.
-/

namespace Jones.OverlapPartition

private def boundaryTag (split : Nat) (c : Crossing n) : Option Bool :=
  if c.index.val = split then some true else if c.index.val+1 = split then some false else none

/-- False denotes the last lower generator and true the first upper
generator. All other crossings are dropped. -/
def adjacentTrace (split : Nat) (w : BraidWord n) : List Bool :=
  w.filterMap (boundaryTag split)

/-- The two generators occur alternately in the cyclic word. -/
def InterleavesAt (split : Nat) (w : BraidWord n) : Prop :=
  adjacentTrace split w = [false,true,false,true] ∨ adjacentTrace split w = [true,false,true,false]

/-- Adjacent alternation is preserved by moving the cut in a cyclic word. -/
theorem interleavesAt_cycle (split : Nat) (u v : BraidWord n)
    (alternates : InterleavesAt split (u ++ v)) : InterleavesAt split (v ++ u) := by
  let a := adjacentTrace split u
  let b := adjacentTrace split v
  have co : ∀ s : Bool, ∀ cut : Fin 5,
      let trace := [s,!s,s,!s]
      trace.drop cut.val ++ trace.take cut.val = [false,true,false,true] ∨
      trace.drop cut.val ++ trace.take cut.val = [true,false,true,false] := by
    decide +kernel
  have rotation : (a ++ b).drop a.length ++ (a ++ b).take a.length = b ++ a := by simp
  simp only [InterleavesAt, adjacentTrace, List.filterMap_append] at alternates ⊢
  change a ++ b = _ ∨ a ++ b = _ at alternates
  change b ++ a = _ ∨ b ++ a = _
  have size : a.length + b.length = 4 := by
    rcases alternates with h | h <;> simpa using congrArg List.length h
  let cut : Fin 5 := ⟨a.length,by omega⟩
  rcases alternates with h | h
  · rw [← rotation,h]
    exact co false cut
  · rw [← rotation,h]
    exact co true cut

private theorem boundaryTag_true (split : Nat) (c : Crossing n) :
    boundaryTag split c = some true ↔ c.index.val = split := by
  by_cases upper : c.index.val = split
  · simp [boundaryTag,upper]
  · simp [boundaryTag,upper]

private theorem boundaryTag_false (split : Nat) (c : Crossing n) :
    boundaryTag split c = some false ↔ c.index.val+1 = split := by
  by_cases upper : c.index.val = split <;> simp [boundaryTag,upper]

/-- The two-symbol projection can be read from the signed subword
retaining exactly the two neighboring indices. -/
theorem adjacentTrace_eq_filter_map (i j : Fin n) (edge : i.val+1 = j.val) (w : BraidWord n) :
    adjacentTrace j.val w =
      (w.filter fun c => decide (c.index = i ∨ c.index = j)).map (fun c => c.index == j) := by
  induction w with
  | nil => rfl
  | cons c tail ih =>
    have upper : c.index.val = j.val ↔ c.index = j :=
      ⟨Fin.ext, fun h => congrArg Fin.val h⟩
    have lower : c.index.val+1 = j.val ↔ c.index = i := by
      constructor
      · intro same
        exact Fin.ext (by omega)
      · intro same
        rw [same,edge]
    have ne : i ≠ j := by
      intro same
      subst j
      omega
    unfold adjacentTrace at ih ⊢
    by_cases atJ : c.index = j
    · simp [boundaryTag,atJ,ih]
    · by_cases atI : c.index = i
      · have valsNe : i.val ≠ j.val := by omega
        simp [boundaryTag,atI,edge,valsNe,ne,ih]
      · simp [boundaryTag,upper,lower,atI,atJ,ih]

private theorem adjacentTrace_count (split : Nat) (w : BraidWord n) (i : Fin n) (b : Bool)
    (tagValue : if b then i.val = split else i.val+1 = split) :
    (adjacentTrace split w).count b = (w.map Crossing.index).count i := by
  simp only [adjacentTrace, List.count_eq_countP, List.countP_filterMap, List.countP_map]
  apply List.countP_congr
  intro c _
  cases tag : boundaryTag split c with
  | none =>
    have neq : c.index ≠ i := by
      intro eq
      have impossible : boundaryTag split c = some b := by
        cases b
        · exact (boundaryTag_false split c).mpr (by simpa [eq] using tagValue)
        · exact (boundaryTag_true split c).mpr (by simpa [eq] using tagValue)
      rw [tag] at impossible
      contradiction
    simp [neq]
  | some bit =>
    have iff : bit = b ↔ c.index = i := by
      constructor
      · intro same
        subst bit
        apply Fin.ext
        cases b
        · have value := (boundaryTag_false split c).mp tag
          simp only [Bool.false_eq_true, ite_false] at tagValue
          omega
        · have value := (boundaryTag_true split c).mp tag
          simp only [ite_true] at tagValue
          omega
      · intro same
        have tag' : boundaryTag split c = some b := by
          cases b
          · exact (boundaryTag_false split c).mpr (by simpa [same] using tagValue)
          · exact (boundaryTag_true split c).mpr (by simpa [same] using tagValue)
        rw [tag] at tag'
        exact Option.some.inj tag'
    simpa [tag,Function.comp_def] using iff

private theorem orderedAt_of_trace_order (split : Nat) (w : BraidWord n)
    (ordered : (adjacentTrace split w).Pairwise fun a b => a = false ∨ b = true) :
    OrderedAt split w := by
  have pair := List.pairwise_filterMap.mp ordered
  apply pair.imp
  intro a b h
  by_cases upper : a.index.val = split
  · refine .inr (fun lower => ?_)
    have impossible := h true ((boundaryTag_true split a).mpr upper) false
      ((boundaryTag_false split b).mpr lower)
    simp at impossible
  · exact .inl upper

private theorem separated_if_trace_rotates (split : Nat) (w : BraidWord n)
    (cut : Nat)
    (sorted : ((adjacentTrace split w).drop cut ++ (adjacentTrace split w).take cut).Pairwise
      fun a b => a = false ∨ b = true) : SeparatedAt split w := by
  let trace := adjacentTrace split w
  have eq := (List.take_append_drop cut trace).symm
  obtain ⟨front,back,full,hf,hb⟩ := List.filterMap_eq_append_iff.mp
    (show adjacentTrace split w = trace.take cut ++ trace.drop cut from eq)
  refine ⟨front,back,full,orderedAt_of_trace_order split (back ++ front) ?_⟩
  rw [adjacentTrace, List.filterMap_append, hb,hf]
  exact sorted

private theorem bool_counts_length (trace : List Bool) :
    trace.count false + trace.count true = trace.length := by
  induction trace with
  | nil => rfl
  | cons b tail ih => cases b <;> simp <;> omega

private theorem binary_order :
    ∀ a b c d : Bool, ([a,b,c,d] : List Bool).count true = 2 →
      ([a,b,c,d] = [false,true,false,true] ∨ [a,b,c,d] = [true,false,true,false]) ∨
      ∃ cut : Fin 4, [a,b,c,d].drop cut.val ++ [a,b,c,d].take cut.val = [false,false,true,true] := by
  decide +kernel

/-- If the two generators on the sides of a split each occur twice,
then either they alternate or a rotation separates them. -/
theorem interleaves_or_separated (split : Nat) (w : BraidWord n) (inside : 0 < split ∧ split < n)
    (low : (w.map Crossing.index).count ⟨split-1,by omega⟩ = 2)
    (high : (w.map Crossing.index).count ⟨split,inside.2⟩ = 2) :
    InterleavesAt split w ∨ SeparatedAt split w := by
  have countLow := (adjacentTrace_count split w ⟨split-1,by omega⟩ false (by change split-1+1 = split; omega)).trans low
  have countHigh := (adjacentTrace_count split w ⟨split,inside.2⟩ true rfl).trans high
  have size := bool_counts_length (adjacentTrace split w)
  rw [countLow,countHigh] at size
  generalize eq : adjacentTrace split w = trace at size countHigh
  rcases trace with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at size
  all_goals try omega
  have tailEmpty : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst tail
  rcases binary_order a b c d countHigh with alternating | ⟨cut,sorted⟩
  · exact .inl (by simpa only [InterleavesAt,eq] using alternating)
  · exact .inr (separated_if_trace_rotates split w cut.val (by
      rw [eq, sorted]
      decide))

private def eraseOccurrence (marked : α → Bool) (rank : Nat) : List α → List α
  | [] => []
  | a :: tail =>
    if marked a then
      match rank with
      | 0 => tail
      | r+1 => a :: eraseOccurrence marked r tail
    else a :: eraseOccurrence marked rank tail

private theorem filterMap_erase_visible (marked : α → Bool) (tag : α → Option β) (label : β → Bool)
    (tagged : ∀ a, marked a = (tag a).any label) (rank : Nat) (w : List α) :
    (eraseOccurrence marked rank w).filterMap tag =
      eraseOccurrence label rank (w.filterMap tag) := by
  induction w generalizing rank with
  | nil => rfl
  | cons a w ih =>
    have mark := tagged a
    cases h : tag a with
    | none => simp [eraseOccurrence, h, mark, ih]
    | some b =>
      cases hb : label b <;> cases rank <;>
        simp [eraseOccurrence, h, mark, hb, ih]

private theorem filterMap_erase_invisible (marked : α → Bool) (tag : α → Option β)
    (miss : ∀ a, marked a = true → tag a = none) (rank : Nat) (w : List α) :
    (eraseOccurrence marked rank w).filterMap tag = w.filterMap tag := by
  induction w generalizing rank with
  | nil => rfl
  | cons a w ih =>
    cases flag : marked a with
    | false => cases h : tag a <;> simp [eraseOccurrence, flag, h, ih]
    | true => cases rank <;> simp [eraseOccurrence, flag, miss a flag, ih]

private theorem eraseOccurrence_split (marked : α → Bool) (rank : Nat) (w : List α)
    (valid : rank < (w.filter marked).length) :
    ∃ front a back, w = front ++ a :: back ∧
      eraseOccurrence marked rank w = front ++ back ∧ marked a = true := by
  induction w generalizing rank with
  | nil => simp at valid
  | cons a w ih =>
    cases flag : marked a with
    | false =>
      obtain ⟨front,b,back,eq,erased,yes⟩ := ih rank (by simpa [flag] using valid)
      exact ⟨a :: front,b,back,by simp [eq],by simp [eraseOccurrence,flag,erased],yes⟩
    | true =>
      cases rank with
      | zero => exact ⟨[],a,w,rfl,by simp [eraseOccurrence,flag],flag⟩
      | succ rank =>
        obtain ⟨front,b,back,eq,erased,yes⟩ := ih rank (by simpa [flag] using valid)
        exact ⟨a :: front,b,back,by simp [eq],by simp [eraseOccurrence,flag,erased],yes⟩

private theorem binary_order_after_erasure :
    ∀ extra a b c d e : Bool, ([a,b,c,d,e] : List Bool).count extra = 3 →
      (∃ cut : Fin 5, ([a,b,c,d,e].drop cut.val ++ [a,b,c,d,e].take cut.val).Pairwise
        fun x y => x = false ∨ y = true) ∨
      ∃ bad : Fin 3, ∀ k : Fin 3, k ≠ bad →
        eraseOccurrence (· == extra) k.val [a,b,c,d,e] = [false,true,false,true] ∨
        eraseOccurrence (· == extra) k.val [a,b,c,d,e] = [true,false,true,false] := by
  decide +kernel

private theorem erase_visible_trace (j : Fin n) (w : BraidWord n) (split rank : Nat) (extra : Bool)
    (side : if extra then j.val = split else j.val+1 = split) :
    adjacentTrace split (eraseOccurrence (fun c : Crossing n => c.index == j) rank w) =
      eraseOccurrence (· == extra) rank (adjacentTrace split w) := by
  apply filterMap_erase_visible
  intro c
  have tagged : boundaryTag split c = some extra ↔ c.index = j := by
    have same : c.index.val = j.val ↔ c.index = j := ⟨Fin.ext,congrArg Fin.val⟩
    cases extra
    · change j.val+1 = split at side
      rw [boundaryTag_false,← side, Nat.add_right_cancel_iff,same]
    · change j.val = split at side
      rw [boundaryTag_true,← side,same]
  cases h : boundaryTag split c with
  | none => simp_all
  | some b => cases b <;> cases extra <;> simp_all

private theorem erase_invisible_trace (j : Fin n) (w : BraidWord n) (split rank : Nat)
    (lower : j.val+1 ≠ split) (upper : j.val ≠ split) :
    adjacentTrace split (eraseOccurrence (fun c : Crossing n => c.index == j) rank w) =
      adjacentTrace split w := by
  apply filterMap_erase_invisible
  intro c marked
  have same := beq_iff_eq.mp marked
  simp [boundaryTag, same, upper, lower]

private theorem interleaves_except_at_rank (j : Fin n) (w : BraidWord n) (split : Nat) (extra : Bool)
    (side : if extra then j.val = split else j.val+1 = split)
    (three : (w.map Crossing.index).count j = 3) (common : (adjacentTrace split w).count (!extra) = 2)
    (notSeparated : ¬ SeparatedAt split w) :
    ∃ bad : Fin 3, ∀ k : Fin 3, k ≠ bad →
      InterleavesAt split (eraseOccurrence (fun c : Crossing n => c.index == j) k.val w) := by
  have triple := (adjacentTrace_count split w j extra side).trans three
  have size := bool_counts_length (adjacentTrace split w)
  have five : (adjacentTrace split w).length = 5 := by cases extra <;> simp at common triple <;> omega
  generalize eq : adjacentTrace split w = trace at five triple
  rcases trace with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,tail⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil,List.length_cons] at five
  all_goals try omega
  have empty : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst tail
  rcases binary_order_after_erasure extra a b c d e triple with ⟨cut,sorted⟩ | ⟨bad,good⟩
  · exact False.elim (notSeparated (separated_if_trace_rotates split w cut.val (by simpa [eq] using sorted)))
  · exact ⟨bad,fun k h => by
      simpa only [InterleavesAt,erase_visible_trace j w split k.val extra side,eq] using good k h⟩

/-- In a word with all generators doubled except one tripled generator,
if no adjacent pair is separated, one of the three occurrences can
be deleted so that every adjacent pair alternates. -/
theorem exists_interleaved_after_removing_tripled (w : BraidWord n) (j : Fin n)
    (three : (w.map Crossing.index).count j = 3)
    (two : ∀ i : Fin n, i ≠ j → (w.map Crossing.index).count i = 2)
    (notSeparated : ∀ split : Nat, 0 < split ∧ split < n → ¬ SeparatedAt split w) :
    ∃ (front back : BraidWord n) (s : Sign), w = front ++ ⟨j,s⟩ :: back ∧
      (∀ i : Fin n, ((front ++ back).map Crossing.index).count i = 2) ∧
      ∀ split : Nat, 0 < split ∧ split < n → InterleavesAt split (front ++ back) := by
  let remove (k : Fin 3) := eraseOccurrence (fun c : Crossing n => c.index == j) k.val w
  have left : ∃ bad : Fin 3, 0 < j.val → ∀ k : Fin 3, k ≠ bad → InterleavesAt j.val (remove k) := by
    by_cases inside : 0 < j.val
    · let i : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
      have diff : i ≠ j := by
        intro same
        have vals := congrArg Fin.val same
        change j.val-1 = j.val at vals
        omega
      have count := (adjacentTrace_count j.val w i false (by change j.val-1+1 = j.val; omega)).trans
        (two i diff)
      obtain ⟨bad,good⟩ := interleaves_except_at_rank j w j.val true rfl three count
        (notSeparated j.val ⟨inside,j.isLt⟩)
      exact ⟨bad,fun _ => good⟩
    · exact ⟨0,fun h => False.elim (inside h)⟩
  have right : ∃ bad : Fin 3, j.val+1 < n →
      ∀ k : Fin 3, k ≠ bad → InterleavesAt (j.val+1) (remove k) := by
    by_cases inside : j.val+1 < n
    · let i : Fin n := ⟨j.val+1,inside⟩
      have diff : i ≠ j := by
        intro same
        have vals := congrArg Fin.val same
        change j.val+1 = j.val at vals
        omega
      have count := (adjacentTrace_count (j.val+1) w i true rfl).trans (two i diff)
      obtain ⟨bad,good⟩ := interleaves_except_at_rank j w (j.val+1) false rfl three count
        (notSeparated (j.val+1) ⟨by omega,inside⟩)
      exact ⟨bad,fun _ => good⟩
    · exact ⟨0,fun h => False.elim (inside h)⟩
  obtain ⟨badLeft,goodLeft⟩ := left
  obtain ⟨badRight,goodRight⟩ := right
  have avoid : ∀ a b : Fin 3, ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by decide +kernel
  obtain ⟨k,skipLeft,skipRight⟩ := avoid badLeft badRight
  have size : (w.filter fun c : Crossing n => c.index == j).length = 3 := by
    rw [List.count_eq_length_filter, List.filter_map, List.length_map] at three
    exact three
  have valid : k.val < (w.filter fun c : Crossing n => c.index == j).length := by
    rw [size]
    exact k.isLt
  obtain ⟨front,⟨idx,s⟩,back,eq,erased,mark⟩ :=
    eraseOccurrence_split (fun c : Crossing n => c.index == j) k.val w valid
  have same : idx = j := beq_iff_eq.mp mark
  subst idx
  have afterErase : remove k = front ++ back := erased
  refine ⟨front,back,s,eq,?_,?_⟩
  · intro i
    by_cases atJ : i = j
    · subst i
      rw [eq] at three
      simp only [List.map_append,List.map_cons,List.count_append,List.count_cons_self] at three
      simp only [List.map_append,List.count_append]
      omega
    · have count := two i atJ
      rw [eq] at count
      simp only [List.map_append,List.map_cons,List.count_append,
        List.count_cons_of_ne (Ne.symm atJ)] at count ⊢
      exact count
  · intro split inside
    rw [← afterErase]
    by_cases atLeft : split = j.val
    · subst split
      exact goodLeft inside.1 k skipLeft
    by_cases atRight : split = j.val+1
    · subst split
      exact goodRight inside.2 k skipRight
    have neqLow : (⟨split-1,by omega⟩ : Fin n) ≠ j := by
      intro same
      have vals := congrArg Fin.val same
      change split-1 = j.val at vals
      omega
    have neqHigh : (⟨split,inside.2⟩ : Fin n) ≠ j := fun same => atLeft (congrArg Fin.val same)
    rcases interleaves_or_separated split w inside (two _ neqLow) (two _ neqHigh) with alternating | sep
    · unfold InterleavesAt
      rw [show remove k = eraseOccurrence (fun c : Crossing n => c.index == j) k.val w from rfl,
        erase_invisible_trace j w split k.val (Ne.symm atRight) (Ne.symm atLeft)]
      exact alternating
    · exact False.elim (notSeparated split inside sep)

end Jones.OverlapPartition
