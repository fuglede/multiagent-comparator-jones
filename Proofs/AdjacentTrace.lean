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

private theorem boundaryTag_true (split : Nat) (c : Crossing n) :
    boundaryTag split c = some true ↔ c.index.val = split := by
  by_cases upper : c.index.val = split
  · simp [boundaryTag,upper]
  · simp [boundaryTag,upper]

private theorem boundaryTag_false (split : Nat) (c : Crossing n) :
    boundaryTag split c = some false ↔ c.index.val+1 = split := by
  by_cases upper : c.index.val = split <;> simp [boundaryTag,upper]

/-- The Boolean trace is the signed two-generator subword with signs erased. -/
theorem adjacentTrace_eq_map_filtered (i j : Fin n) (adjacent : i.val+1 = j.val) (w : BraidWord n) :
    adjacentTrace j.val w =
      (w.filter fun c => decide (c.index = i ∨ c.index = j)).map (fun c => c.index == j) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have upper : c.index.val = j.val ↔ c.index = j := ⟨Fin.ext,fun eq => congrArg Fin.val eq⟩
    have lower : c.index.val+1 = j.val ↔ c.index = i := by
      rw [← adjacent]
      exact ⟨fun h => Fin.ext (by omega),fun h => by rw [h]⟩
    by_cases atUpper : c.index = j
    · simpa [adjacentTrace,boundaryTag,upper,atUpper] using congrArg (true :: ·) ih
    · by_cases atLower : c.index = i
      · have tag := (boundaryTag_false j.val c).mpr (lower.mpr atLower)
        have distinct : i ≠ j := by intro h; rw [h] at adjacent; omega
        simpa [adjacentTrace,List.filterMap_cons,tag,atLower,distinct] using congrArg (false :: ·) ih
      · simpa [adjacentTrace,boundaryTag,upper,lower,atUpper,atLower] using ih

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
    (sorted : (adjacentTrace split w).drop cut ++ (adjacentTrace split w).take cut =
      [false,false,true,true]) : SeparatedAt split w := by
  let trace := adjacentTrace split w
  have eq := (List.take_append_drop cut trace).symm
  obtain ⟨front,back,full,hf,hb⟩ := List.filterMap_eq_append_iff.mp
    (show adjacentTrace split w = trace.take cut ++ trace.drop cut from eq)
  refine ⟨front,back,full,orderedAt_of_trace_order split (back ++ front) ?_⟩
  rw [adjacentTrace, List.filterMap_append, hb,hf]
  rw [show trace.drop cut ++ trace.take cut = [false,false,true,true] from sorted]
  decide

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
  have total (trace : List Bool) : trace.count false + trace.count true = trace.length := by
    induction trace with
    | nil => rfl
    | cons b tail ih => cases b <;> simp <;> omega
  have size := total (adjacentTrace split w)
  rw [countLow,countHigh] at size
  generalize eq : adjacentTrace split w = trace at size countHigh
  rcases trace with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at size
  all_goals try omega
  have tailEmpty : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst tail
  rcases binary_order a b c d countHigh with alternating | ⟨cut,sorted⟩
  · exact .inl (by simpa only [InterleavesAt,eq] using alternating)
  · exact .inr (separated_if_trace_rotates split w cut.val (by simpa only [eq] using sorted))

end Jones.OverlapPartition
