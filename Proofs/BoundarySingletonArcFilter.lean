import Proofs.BoundaryDoubleReduction

/-! A checked sign filter for singleton neighbors in cyclic boundary arcs. -/

namespace Jones.BoundaryDouble

private def skips (i : Fin n) (c : Crossing n) : Bool := c.index != i

private def arcPass (j : Fin n) (s t : Sign) (arc : BraidWord n) : Bool :=
  match arc.filter (fun c => c.index == j) with
  | [middle] => middle.sign != s && middle.sign != t
  | _ => true

/-- When a boundary generator occurs twice, inspect each cyclic arc with
exactly one crossing at its neighbor. That middle sign must oppose both ends. -/
def singletonNeighborArcsPass (w : BraidWord n) (i j : Fin n) : Bool :=
  if (w.map Crossing.index).count i = 2 then
    let before := w.takeWhile (skips i)
    match w.dropWhile (skips i) with
    | first :: tail =>
      let arc := tail.takeWhile (skips i)
      match tail.dropWhile (skips i) with
      | second :: after => arcPass j first.sign second.sign arc &&
          arcPass j second.sign first.sign (after ++ before)
      | [] => true
    | [] => true
  else true

private theorem index_of_drop_head (i : Fin n) {w : BraidWord n} {head : Crossing n} {tail : BraidWord n}
    (split : w.dropWhile (skips i) = head :: tail) : head.index = i := by
  induction w with
  | nil => simp at split
  | cons c rest ih =>
    by_cases atI : c.index = i
    · have h : c :: rest = head :: tail := by simpa [List.dropWhile_cons,skips,atI] using split
      cases h
      exact atI
    · exact ih (by simpa [List.dropWhile_cons,skips,atI] using split)

private theorem skipped (i : Fin n) {w : BraidWord n} {c : Crossing n}
    (member : c ∈ w.takeWhile (skips i)) : c.index.val ≠ i.val := by
  have skip : skips i c = true := List.all_eq_true.mp List.all_takeWhile c member
  intro same
  simp [skips,Fin.ext same] at skip

private theorem arcPass_or_shorten (i j : Fin n) (s t : Sign) (arc rest : BraidWord n)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (onlyNeighbor : ∀ k : Fin n, i.val + 1 = k.val ∨ k.val + 1 = i.val → k = j)
    (noI : ∀ c ∈ arc ++ rest, c.index.val ≠ i.val) :
    arcPass j s t arc = true ∨
      ∃ small : Braid, small.word.length+1 = (⟨i,s⟩ :: arc ++ ⟨i,t⟩ :: rest).length ∧
        MarkovEquivalent ⟨n,⟨i,s⟩ :: arc ++ ⟨i,t⟩ :: rest⟩ small := by
  cases near : arc.filter (fun c => c.index == j) with
  | nil => exact .inl (by simp [arcPass,near])
  | cons c cs =>
    cases cs with
    | cons d ds => exact .inl (by simp [arcPass,near])
    | nil =>
      by_cases compatible : s = c.sign ∨ t = c.sign
      · have member : c ∈ arc.filter (fun c => c.index == j) := by simp [near]
        obtain ⟨inArc,atJ⟩ := List.mem_filter.mp member
        have once : (arc.map Crossing.index).count j = 1 := by
          rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
          simp only [Function.comp_def,near,List.length_cons,List.length_nil]
        obtain ⟨small,_,size,move⟩ := collapse_of_singleton_neighbor_arc i j s t arc rest
          adjacent onlyNeighbor noI once inArc (beq_iff_eq.mp atJ) compatible
        exact .inr ⟨small,size,move⟩
      · have oppositeS : c.sign ≠ s := fun same => compatible (.inl same.symm)
        have oppositeT : c.sign ≠ t := fun same => compatible (.inr same.symm)
        exact .inl (by simp [arcPass,near,oppositeS,oppositeT])

theorem singletonNeighborArcsPass_or_shorten (w : BraidWord n) (i j : Fin n)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (onlyNeighbor : ∀ k : Fin n, i.val + 1 = k.val ∨ k.val + 1 = i.val → k = j) :
    singletonNeighborArcsPass w i j = true ∨
      ∃ small : Braid, small.word.length+1 = w.length ∧ MarkovEquivalent ⟨n,w⟩ small := by
  by_cases doubled : (w.map Crossing.index).count i = 2
  · cases first : w.dropWhile (skips i) with
    | nil => exact .inl (by simp [singletonNeighborArcsPass,doubled,first])
    | cons firstCross tail =>
      cases second : tail.dropWhile (skips i) with
      | nil => exact .inl (by simp [singletonNeighborArcsPass,doubled,first,second])
      | cons secondCross after =>
        let before := w.takeWhile (skips i)
        let arc := tail.takeWhile (skips i)
        have firstEq := index_of_drop_head i first
        have secondEq := index_of_drop_head i second
        obtain ⟨a,s⟩ := firstCross
        obtain ⟨b,t⟩ := secondCross
        change a = i at firstEq
        change b = i at secondEq
        subst a b
        have firstSplit : before ++ ⟨i,s⟩ :: tail = w := by
          rw [← first]
          exact List.takeWhile_append_dropWhile
        have secondSplit : arc ++ ⟨i,t⟩ :: after = tail := by
          rw [← second]
          exact List.takeWhile_append_dropWhile
        have whole : before ++ (⟨i,s⟩ :: arc ++ ⟨i,t⟩ :: after) = w := by
          change before ++ ⟨i,s⟩ :: (arc ++ ⟨i,t⟩ :: after) = w
          rw [secondSplit,firstSplit]
        have tailZero : (after.map Crossing.index).count i = 0 := by
          rw [← whole] at doubled
          simp only [List.map_append,List.map_cons,List.count_append,List.count_cons_self] at doubled
          omega
        have outside : ∀ c ∈ after, c.index.val ≠ i.val := by
          intro c hc same
          have member : i ∈ after.map Crossing.index := List.mem_map.mpr ⟨c,hc,Fin.ext same⟩
          have nonzero := List.count_pos_iff.mpr member
          omega
        have across : ∀ c ∈ arc ++ (after ++ before), c.index.val ≠ i.val := by
          intro c hc
          rcases List.mem_append.mp hc with inArc | rest
          · exact skipped i inArc
          · rcases List.mem_append.mp rest with inAfter | inBefore
            · exact outside c inAfter
            · exact skipped i inBefore
        have rotate : MarkovEquivalent ⟨n,w⟩ ⟨n,⟨i,s⟩ :: arc ++ ⟨i,t⟩ :: (after ++ before)⟩ := by
          rw [← whole]
          simpa only [List.cons_append,List.append_assoc] using
            MarkovEquivalent.step (.cycle before (⟨i,s⟩ :: arc ++ ⟨i,t⟩ :: after))
        have shorten (small : Braid)
            (size : small.word.length+1 = (⟨i,s⟩ :: arc ++ ⟨i,t⟩ :: (after ++ before)).length)
            (move : MarkovEquivalent ⟨n,⟨i,s⟩ :: arc ++ ⟨i,t⟩ :: (after ++ before)⟩ small) :
            ∃ small : Braid, small.word.length+1 = w.length ∧ MarkovEquivalent ⟨n,w⟩ small := by
          refine ⟨small,?_,rotate.trans move⟩
          rw [← whole,size]
          simp only [List.length_append,List.length_cons]
          omega
        rcases arcPass_or_shorten i j s t arc (after ++ before) adjacent onlyNeighbor across with
          firstPass | ⟨small,size,move⟩
        · rcases arcPass_or_shorten i j t s (after ++ before) arc adjacent onlyNeighbor
            (fun c hc => across c (List.mem_append.mpr (List.mem_append.mp hc).symm)) with
          secondPass | ⟨small,size,move⟩
          · exact .inl (by simp [singletonNeighborArcsPass,doubled,first,second,firstPass,secondPass,arc,before])
          · have swap : MarkovEquivalent ⟨n,⟨i,s⟩ :: arc ++ ⟨i,t⟩ :: (after ++ before)⟩
                ⟨n,⟨i,t⟩ :: (after ++ before) ++ ⟨i,s⟩ :: arc⟩ := by
              simpa only [List.cons_append] using
                MarkovEquivalent.step (.cycle (⟨i,s⟩ :: arc) (⟨i,t⟩ :: (after ++ before)))
            refine Or.inr (shorten small ?_ (swap.trans move))
            rw [size]
            simp only [List.length_append,List.length_cons]
            omega
        · exact .inr (shorten small size move)
  · exact .inl (by simp [singletonNeighborArcsPass,doubled])

/-- Check the singleton-neighbor condition at the two ends of the braid. -/
def singletonBoundaryArcsPass (w : BraidWord n) : Bool :=
  if width : 2 ≤ n then
    singletonNeighborArcsPass w ⟨0,by omega⟩ ⟨1,by omega⟩ &&
      singletonNeighborArcsPass w ⟨n-1,by omega⟩ ⟨n-2,by omega⟩
  else true

theorem singletonBoundaryArcsPass_or_shorten (w : BraidWord n) :
    singletonBoundaryArcsPass w = true ∨
      ∃ small : Braid, small.word.length+1 = w.length ∧ MarkovEquivalent ⟨n,w⟩ small := by
  unfold singletonBoundaryArcsPass
  split
  next width =>
    rcases singletonNeighborArcsPass_or_shorten w ⟨0,by omega⟩ ⟨1,by omega⟩ (.inl rfl)
        (fun k close => Fin.ext (by
          change 0+1 = k.val ∨ k.val+1 = 0 at close
          show k.val = 1
          omega)) with left | done
    · rcases singletonNeighborArcsPass_or_shorten w ⟨n-1,by omega⟩ ⟨n-2,by omega⟩
        (.inr (by change n-2+1 = n-1; omega)) (fun k close => Fin.ext (by
          have inside := k.isLt
          change n-1+1 = k.val ∨ k.val+1 = n-1 at close
          show k.val = n-2
          omega)) with right | done
      · exact .inl (by simp only [left,right,Bool.and_self])
      · exact .inr done
    · exact .inr done
  next => exact .inl rfl

end Jones.BoundaryDouble
