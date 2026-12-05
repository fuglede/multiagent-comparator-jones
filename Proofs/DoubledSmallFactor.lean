import Proofs.DoubledOverlapObstruction
import Proofs.SingletonCutSmallFactor

/-! A doubled three-strand unit-Jones factor can be removed from
either end of an overlapping braid. -/

namespace Jones.OverlapPartition

open SingletonCut SignedArtin

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 :=
  (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i

private theorem alternating_order (i j k l : Fin 2) :
    ([i,j,k,l] : List (Fin 2)).count 0 = 2 →
    ClosurePermutation.cycleCount [i,j,k,l] = 1 →
    [i,j,k,l] = [0,1,0,1] ∨ [i,j,k,l] = [1,0,1,0] := by
  rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl <;>
    rcases fin_two k with rfl | rfl <;> rcases fin_two l with rfl | rfl <;> decide +kernel

private def alt (i j : Fin 2) (a b c d : Sign) : BraidWord 2 :=
  [⟨i,a⟩,⟨j,b⟩,⟨i,c⟩,⟨j,d⟩]

private structure Rewrite (w : BraidWord 2) where
  word : BraidWord 2
  sound : Equivalent w word

private def rewrite (i j : Fin 2) (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val)
    (a b c d : Sign) : Option (Rewrite (alt i j a b c d)) :=
  ((braidReplacement i j a b c adjacent).map fun step =>
    ⟨step.val ++ [⟨j,d⟩],by simpa only [alt,List.cons_append,List.nil_append] using step.property.context [] [⟨j,d⟩]⟩).orElse fun _ =>
    (braidReplacement j i b c d adjacent.symm).map fun step =>
      ⟨⟨i,a⟩ :: step.val,by simpa [alt] using step.property.context [⟨i,a⟩] []⟩

private def hasSingleton (w : BraidWord 2) : Bool :=
  (List.finRange 2).any fun i => (w.map Crossing.index).count i == 1

private theorem rewrite_ok (i j : Fin 2) (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val)
    (a b c d : Sign) :
    (a = c ∧ b = d ∧ b = a.flip) ∨
      (rewrite i j adjacent a b c d).any (fun step => hasSingleton step.word) = true := by
  rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl <;> try omega
  · rw [show adjacent = .inl rfl from Subsingleton.elim _ _]
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  · rw [show adjacent = .inr rfl from Subsingleton.elim _ _]
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem rewrite_of_unit (i j : Fin 2) (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val)
    (a b c d : Sign) (knot : IsKnot ⟨2,alt i j a b c d⟩)
    (unit : jonesCoefficient ⟨2,alt i j a b c d⟩ = oneCoefficient) :
    ∃ word : BraidWord 2, Equivalent (alt i j a b c d) word ∧
      ∃ k : Fin 2, (word.map Crossing.index).count k = 1 := by
  rcases rewrite_ok i j adjacent a b c d with ⟨ac,bd,sign⟩ | accepted
  · subst c d b
    have same : i ≠ j := by intro eq; subst j; omega
    rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl <;>
      try exact False.elim (same rfl)
    · apply False.elim
      apply pair_ne_unit (alt 0 1 a a.flip a a.flip) knot _ a _ _ unit
      · intro k
        rcases fin_two k with rfl | rfl <;> rfl
      · intro x mem index
        simp only [alt,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> first | rfl |
          exact False.elim ((by decide : (1 : Fin 2).val ≠ 0) index)
      · intro x mem index
        simp only [alt,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> first | rfl |
          exact False.elim ((by decide : (0 : Fin 2).val ≠ 1) index)
    · apply False.elim
      apply pair_ne_unit (alt 1 0 a a.flip a a.flip) knot _ a.flip _ _ unit
      · intro k
        rcases fin_two k with rfl | rfl <;> rfl
      · intro x mem index
        simp only [alt,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> first | rfl |
          exact False.elim ((by decide : (1 : Fin 2).val ≠ 0) index)
      · intro x mem index
        simp only [alt,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> first
        | exact False.elim ((by decide : (0 : Fin 2).val ≠ 1) index)
        | cases a <;> rfl
  · cases h : rewrite i j adjacent a b c d with
    | none => simp [h] at accepted
    | some step =>
      have single : hasSingleton step.word = true := by simpa [h] using accepted
      obtain ⟨k,_,once⟩ := List.any_eq_true.mp single
      exact ⟨step.word,step.sound,k,beq_iff_eq.mp once⟩

/-- A doubled two-gap unit-Jones knot has an Artin representative
with a singleton crossing. The Artin moves stay in the factor. -/
theorem singleton_of_doubled_unit_factor (w : BraidWord 2) (knot : IsKnot ⟨2,w⟩)
    (unit : jonesCoefficient ⟨2,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 2, (w.map Crossing.index).count i = 2) :
    ∃ word : BraidWord 2, Equivalent w word ∧
      ∃ k : Fin 2, (word.map Crossing.index).count k = 1 := by
  have length : w.length = 4 := (length_and_parity_of_doubled ⟨2,w⟩ knot double).1
  rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,w⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at length
  all_goals try omega
  have empty : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst w
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  obtain ⟨k,c⟩ := c
  obtain ⟨l,d⟩ := d
  have cycles : ClosurePermutation.cycleCount [i,j,k,l] = 1 := by
    have eq := ClosurePermutation.componentCount_eq_cycleCount
      ([⟨i,a⟩,⟨j,b⟩,⟨k,c⟩,⟨l,d⟩] : BraidWord 2)
    exact eq.symm.trans knot
  have counts : ([i,j,k,l] : List (Fin 2)).count 0 = 2 := double 0
  rcases alternating_order i j k l counts cycles with h | h <;>
    simp only [List.cons.injEq,and_true] at h
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact rewrite_of_unit 0 1 (.inl rfl) a b c d knot unit
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact rewrite_of_unit 1 0 (.inr rfl) a b c d knot unit

private def squeeze (w : BraidWord 2) : BraidWord 1 := w.map fun c => ⟨0,c.sign⟩

private theorem squeeze_map (w : BraidWord 2) (i : Fin 2) (embed : Crossing 1 → Crossing 2)
    (applyEmbed : ∀ s, embed ⟨0,s⟩ = ⟨i,s⟩) (all : ∀ c ∈ w, c.index = i) :
    (squeeze w).map embed = w := by
  rw [squeeze,List.map_map]
  conv => rhs; rw [← List.map_id w]
  apply List.map_congr_left
  intro c hc
  change embed ⟨0,c.sign⟩ = c
  rw [applyEmbed,← all c hc]

private theorem trim_singleton_low (w : BraidWord 2) (high : BraidWord right) (i : Fin 2)
    (once : (w.map Crossing.index).count i = 1) :
    ∃ small : BraidWord 1, MarkovEquivalent (overlap w high) (overlap small high) := by
  obtain ⟨front,⟨j,s⟩,back,rfl,idx,outside⟩ := GeneratorCut.split_of_count_one w i once
  change j = i at idx
  subst j
  rcases fin_two i with rfl | rfl
  · have other (c : Crossing 2) (hc : c ∈ back ++ front) : c.index = 1 := by
      rcases fin_two c.index with zero | one
      · exact False.elim (outside c hc (congrArg Fin.val zero))
      · exact one
    have before := squeeze_map front 1 LeftDestabilization.shiftCrossing (fun _ => rfl)
      (fun c h => other c (List.mem_append_right _ h))
    have after := squeeze_map back 1 LeftDestabilization.shiftCrossing (fun _ => rfl)
      (fun c h => other c (List.mem_append_left _ h))
    refine ⟨squeeze front ++ squeeze back,?_⟩
    simpa only [before,after] using overlap_trim_left_low (squeeze front) (squeeze back) high s
  · have other (c : Crossing 2) (hc : c ∈ back ++ front) : c.index = 0 := by
      rcases fin_two c.index with zero | one
      · exact zero
      · exact False.elim (outside c hc (congrArg Fin.val one))
    have before := squeeze_map front 0 Crossing.widen (fun _ => rfl)
      (fun c h => other c (List.mem_append_right _ h))
    have after := squeeze_map back 0 Crossing.widen (fun _ => rfl)
      (fun c h => other c (List.mem_append_left _ h))
    refine ⟨squeeze back ++ squeeze front,?_⟩
    simpa only [before,after,show Fin.last 1 = 1 from rfl] using overlap_trim_right_low (squeeze front) (squeeze back) high s

private theorem turned_count (w : BraidWord n) (i : Fin n) :
    ((w.reverse.map HorizontalReflection.reflectCrossing).map Crossing.index).count i.rev =
      (w.map Crossing.index).count i := by
  simp only [List.map_map,List.count_eq_countP,List.countP_map,List.countP_reverse]
  apply List.countP_congr
  intro c _
  simp [HorizontalReflection.reflectCrossing]

private theorem trim_singleton_high (low : BraidWord left) (w : BraidWord 2) (i : Fin 2)
    (once : (w.map Crossing.index).count i = 1) :
    ∃ small : BraidWord 1, MarkovEquivalent (overlap low w) (overlap low small) := by
  open BraidOrderSymmetry HorizontalReflection in
  obtain ⟨small,move⟩ := trim_singleton_low (w.reverse.map reflectCrossing)
    (low.reverse.map reflectCrossing) i.rev ((turned_count w i).trans once)
  open BraidOrderSymmetry HorizontalReflection in
  refine ⟨small.reverse.map reflectCrossing,?_⟩
  open BraidOrderSymmetry in
  rw [← reverseReflect_overlap] at move
  have turned := markov_reverseReflect move
  rw [reverseReflect_twice,reverseReflect_overlap] at turned
  have twice : (low.reverse.map HorizontalReflection.reflectCrossing).reverse.map
      HorizontalReflection.reflectCrossing = low := by
    simp [List.map_reverse,List.map_map,Function.comp_def,HorizontalReflection.reflectCrossing]
  rwa [twice] at turned

/-- A unit-Jones lower factor on three strands can be removed once it has
an index that occurs exactly once. -/
theorem overlap_remove_singleton_low (low : BraidWord 2) (high : BraidWord right)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (i : Fin 2) (once : (low.map Crossing.index).count i = 1) :
    MarkovEquivalent (overlap low high) ⟨right,high⟩ := by
  obtain ⟨small,trim⟩ := trim_singleton_low low high i once
  obtain ⟨_,_,smallUnit,_⟩ := overlap_unit_knot_factors small high (isKnot_of_markov trim knot)
    ((jonesCoefficient_markov trim).symm.trans unit)
  exact trim.trans (overlap_remove_small_low small high (by decide) smallUnit)

/-- Remove a doubled, unit-Jones three-strand factor on the lower side. -/
theorem overlap_remove_doubled_low (low : BraidWord 2) (high : BraidWord right)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (double : ∀ i : Fin 2, (low.map Crossing.index).count i = 2) :
    MarkovEquivalent (overlap low high) ⟨right,high⟩ := by
  obtain ⟨kl,_,ul,_⟩ := overlap_unit_knot_factors low high knot unit
  obtain ⟨word,artin,i,once⟩ := singleton_of_doubled_unit_factor low kl ul double
  have move := overlap_artin_low artin high
  exact move.trans (overlap_remove_singleton_low word high (isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit) i once)

/-- Remove a doubled, unit-Jones three-strand factor on the upper side. -/
theorem overlap_remove_doubled_high (low : BraidWord left) (high : BraidWord 2)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (double : ∀ i : Fin 2, (high.map Crossing.index).count i = 2) :
    MarkovEquivalent (overlap low high) ⟨left,low⟩ := by
  obtain ⟨_,kh,_,uh⟩ := overlap_unit_knot_factors low high knot unit
  obtain ⟨word,artin,i,once⟩ := singleton_of_doubled_unit_factor high kh uh double
  obtain ⟨small,trim⟩ := trim_singleton_high low word i once
  have move := (overlap_artin_high low artin).trans trim
  obtain ⟨_,_,_,smallUnit⟩ := overlap_unit_knot_factors low small (isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit)
  exact move.trans (overlap_remove_small_high low small (by decide) smallUnit)

end Jones.OverlapPartition
