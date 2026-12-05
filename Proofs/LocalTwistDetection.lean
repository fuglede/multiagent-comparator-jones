import Proofs.AdjacentTwistAdequacy
import Proofs.SingletonCutUnitFactors
import Proofs.MinimalBraid

/-! The local adequacy criterion survives a cut at a singleton generator. -/

namespace Jones.AdjacentTwistAdequacy

open SingletonCut

/-- Each occurrence of a repeated generator is adjacent to a copy of the
same crossing, or is isolated from other crossings of the same sign. -/
def LocalTwists (w : BraidWord n) : Prop :=
  ∀ (front : BraidWord n) c (back : BraidWord n), w = front ++ c :: back →
    2 ≤ (w.map Crossing.index).count c.index →
    front.getLast? = some c ∨ back.head? = some c ∨ Isolated w c

private theorem neighbor_or_isolated (w : BraidWord n) (localTwists : LocalTwists w)
    {r : Nat} {c : Crossing n} (atCrossing : w[r]? = some c)
    (repeated : 2 ≤ (w.map Crossing.index).count c.index) : HasNeighbor w r c ∨ Isolated w c := by
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp atCrossing
  let front := w.take r
  let back := w.drop (r+1)
  have split : w = front ++ c :: back := by
    change w = w.take r ++ c :: w.drop (r+1)
    rw [← eq,← List.drop_eq_getElem_cons bound,List.take_append_drop]
  have pos : front.length = r := by simp [front,Nat.min_eq_left (Nat.le_of_lt bound)]
  rcases localTwists front c back split repeated with prev | next | apart
  · obtain ⟨head,hlen⟩ := List.getLast?_eq_some_iff.mp prev
    have adjacent : head.length+1 = r := by rw [hlen,List.length_append] at pos; exact pos
    exact .inl ⟨head.length,.inl adjacent,by simp [split,hlen,List.append_assoc]⟩
  · obtain ⟨tail,htail⟩ := List.head?_eq_some_iff.mp next
    exact .inl ⟨r+1,.inr rfl,by simp [split,htail,pos]⟩
  · exact .inr apart

private theorem localTwists_of_filter (w : BraidWord n) (localTwists : LocalTwists w)
    (p : Crossing n → Bool) : LocalTwists (w.filter p) := by
  intro front c back split repeated
  have sub := ((List.filter_sublist (p := p) (l := w)).map Crossing.index).count_le c.index
  obtain ⟨before,rest,all,filteredBefore,filteredRest⟩ := List.filter_eq_append_iff.mp split
  obtain ⟨skipped,after,restSplit,absent,keep,filteredAfter⟩ := List.filter_eq_cons_iff.mp filteredRest
  have skip : skipped.filter p = [] := List.filter_eq_nil_iff.mpr absent
  have grouped : w = (before ++ skipped) ++ c :: after := by rw [all,restSplit,List.append_assoc]
  rcases localTwists _ c _ grouped (by omega) with prev | next | apart
  · obtain ⟨initial,prev⟩ := List.getLast?_eq_some_iff.mp prev
    have eq := congrArg (List.filter p) prev
    exact .inl (List.getLast?_eq_some_iff.mpr
      ⟨initial.filter p,by simpa [filteredBefore,skip,keep] using eq⟩)
  · obtain ⟨tail,next⟩ := List.head?_eq_some_iff.mp next
    exact .inr (.inl (List.head?_eq_some_iff.mpr ⟨tail.filter p,by simp [← filteredAfter,next,keep]⟩))
  · exact .inr (.inr (fun d hd => apart d (List.mem_filter.mp hd).1))

private theorem localTwists_of_rotate_delete (front back : BraidWord n) (cut : Crossing n)
    (localTwists : LocalTwists (front ++ cut :: back))
    (unique : ∀ c ∈ back ++ front, c ≠ cut) : LocalTwists (back ++ front) := by
  intro before c after split repeated
  have notCut : c ≠ cut := unique c (by simp [split])
  have repeatOrig : 2 ≤ ((front ++ cut :: back).map Crossing.index).count c.index := by
    simp only [List.map_append,List.map_cons,List.count_append,List.count_cons] at repeated ⊢
    omega
  have memOrig {x : Crossing n} (hx : x ∈ back ++ front) : x ∈ front ++ cut :: back := by
    rcases List.mem_append.mp hx with hb | hf
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
    · exact List.mem_append_left _ hf
  have fromFront (head : BraidWord n) (pre : before = back ++ head) (post : front = head ++ c :: after) :
      before.getLast? = some c ∨ after.head? = some c ∨ Isolated (back ++ front) c := by
    have part : front ++ cut :: back = head ++ c :: (after ++ cut :: back) := by
      simp [post,List.append_assoc]
    rcases localTwists _ _ _ part repeatOrig with prev | next | apart
    · exact .inl (by simp [pre,prev])
    · exact .inr (.inl (by
        cases after with
        | nil => exact (notCut (by simpa using next.symm)).elim
        | cons d tail => simpa using next))
    · exact .inr (.inr (fun d hd => apart d (memOrig hd)))
  rcases List.append_eq_append_iff.mp split with ⟨head,pre,post⟩ | ⟨tail,pre,post⟩
  · exact fromFront head pre post
  · cases tail with
    | nil => exact fromFront [] (by simp [pre]) (by simpa using post.symm)
    | cons d tail =>
      have eq := List.cons.inj (by simpa only [List.cons_append] using post)
      obtain ⟨rfl,rfl⟩ := eq
      have part : front ++ cut :: back = (front ++ cut :: before) ++ c :: tail := by
        simp [pre,List.append_assoc]
      rcases localTwists _ _ _ part repeatOrig with prev | next | apart
      · have same : (cut :: before).getLast? = some c := by simpa using prev
        cases before with
        | nil => exact (notCut (by simpa using same.symm)).elim
        | cons d rest => exact .inl (by simpa using same)
      · exact .inr (.inl (by simp [next]))
      · exact .inr (.inr (fun d hd => apart d (memOrig hd)))

private theorem lift_injective (offset : Nat) (fits : offset+k ≤ n)
    {c d : Crossing k} (same : liftCrossing offset fits c = liftCrossing offset fits d) : c = d := by
  have indices := congrArg (fun x : Crossing n => x.index.val) same
  change c.index.val+offset = d.index.val+offset at indices
  have signs := congrArg Crossing.sign same
  have index : c.index = d.index := Fin.ext (by omega)
  cases c
  cases d
  simp only [Crossing.mk.injEq]
  exact ⟨index,signs⟩

private theorem localTwists_of_lift (w : BraidWord k) (offset : Nat) (fits : offset+k ≤ n)
    (localTwists : LocalTwists (w.map (liftCrossing offset fits))) : LocalTwists w := by
  intro front c back split repeated
  let lift := liftCrossing offset fits
  have liftedSplit : w.map lift = front.map lift ++ lift c :: back.map lift := by simp [split]
  let indices (i : Fin k) : Fin n := (lift ⟨i,.positive⟩).index
  have count := List.count_le_count_map (l := w.map Crossing.index) (f := indices) (x := c.index)
  have liftedCount : 2 ≤ ((w.map lift).map Crossing.index).count (lift c).index := by
    apply Nat.le_trans repeated
    simp only [List.map_map] at count ⊢
    exact count
  rcases localTwists _ _ _ liftedSplit liftedCount with prev | next | apart
  · rw [List.getLast?_map] at prev
    cases eq : front.getLast? with
    | none => simp [eq] at prev
    | some a => exact .inl (congrArg some (lift_injective offset fits (by simpa [eq] using prev)))
  · rw [List.head?_map] at next
    cases eq : back.head? with
    | none => simp [eq] at next
    | some a => exact .inr (.inl (congrArg some (lift_injective offset fits (by simpa [eq] using next))))
  · apply Or.inr ∘ Or.inr
    intro d hd same distinct
    have liftedDistinct : (lift d).index ≠ (lift c).index := by
      intro eq
      have val := congrArg Fin.val eq
      change d.index.val+offset = c.index.val+offset at val
      exact distinct (Fin.ext (by omega))
    have far := apart (lift d) (List.mem_map_of_mem hd) same liftedDistinct
    change c.index.val+offset+1 < d.index.val+offset ∨ d.index.val+offset+1 < c.index.val+offset at far
    omega

private theorem length_eq_gaps_at_cut (front back : BraidWord (left+right+1)) (s : Sign)
    (unique : ∀ c ∈ back ++ front, c.index.val ≠ left)
    (smallerLeft : ∀ w : BraidWord left, HomogeneousGenerators w → LocalTwists w → IsKnot ⟨left,w⟩ →
      jonesCoefficient ⟨left,w⟩ = oneCoefficient → w.length = left)
    (smallerRight : ∀ w : BraidWord right, HomogeneousGenerators w → LocalTwists w → IsKnot ⟨right,w⟩ →
      jonesCoefficient ⟨right,w⟩ = oneCoefficient → w.length = right) :
    let w := front ++ ⟨seam left right,s⟩ :: back
    HomogeneousGenerators w → LocalTwists w → IsKnot ⟨left+right+1,w⟩ →
      jonesCoefficient ⟨left+right+1,w⟩ = oneCoefficient → w.length = left+right+1 := by
  dsimp only
  intro uniform localTwists knot unit
  obtain ⟨low,high,lowPart,highPart,_,knotFactors,product⟩ := factor_with_parts front back s unique
  obtain ⟨kl,kh⟩ := knotFactors knot
  obtain ⟨lu,hu⟩ := unit_factors_of_convolution_one kl kh
    (funext fun e => (product e).symm.trans (congrFun unit e))
  have rotated := localTwists_of_rotate_delete front back ⟨seam left right,s⟩ localTwists
    (fun c hc same => unique c hc (congrArg (fun a => a.index.val) same))
  have narrowUniform {width offset : Nat} (fits : offset+width ≤ left+right+1) (word : BraidWord width)
      (keep : ∀ c ∈ word.map (liftCrossing offset fits), c ∈ back ++ front) : HomogeneousGenerators word := by
    have inOriginal (c : Crossing width) (hc : c ∈ word) :
        liftCrossing offset fits c ∈ front ++ ⟨seam left right,s⟩ :: back := by
      rcases List.mem_append.mp (keep _ (List.mem_map_of_mem hc)) with inBack | inFront
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ inBack)
      · exact List.mem_append_left _ inFront
    intro c hc d hd same
    exact uniform _ (inOriginal c hc) _ (inOriginal d hd) (by
      apply Fin.ext
      change c.index.val+offset = d.index.val+offset
      rw [same])
  have lowUniform := narrowUniform (offset := 0) (by omega) low (by
    intro c hc
    rw [lowPart] at hc
    exact (List.mem_filter.mp hc).1)
  have highUniform := narrowUniform (offset := left+1) (by omega) high (by
    intro c hc
    rw [highPart] at hc
    exact (List.mem_filter.mp hc).1)
  have lowTwists : LocalTwists low := localTwists_of_lift low 0 (by omega : 0+left ≤ left+right+1) (by
    rw [lowPart]
    exact localTwists_of_filter _ rotated _)
  have highTwists : LocalTwists high := localTwists_of_lift high (left+1) (by omega : left+1+right ≤ left+right+1) (by
    rw [highPart]
    exact localTwists_of_filter _ rotated _)
  have lowLen := smallerLeft low lowUniform lowTwists kl lu
  have highLen := smallerRight high highUniform highTwists kh hu
  have lowMap := congrArg List.length lowPart
  have highMap := congrArg List.length highPart
  have parts := (GeneratorCut.partition_perm left (back ++ front) unique).length_eq
  simp only [List.length_map] at lowMap highMap
  simp only [List.length_append,List.length_cons] at parts ⊢
  omega

/-- A homogeneous unit-Jones knot with the local twist condition has minimum
word length. Singleton cuts preserve the condition on both factors. -/
theorem length_eq_gaps_of_unit (w : BraidWord n) (uniform : HomogeneousGenerators w) (localTwists : LocalTwists w)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : w.length = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases singleton : ∃ i : Fin n, (w.map Crossing.index).count i = 1
    · obtain ⟨i,once⟩ := singleton
      have member : i ∈ w.map Crossing.index := List.count_pos_iff.mp (by omega)
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
      obtain ⟨front,back,rfl⟩ := List.append_of_mem hc
      simp only [List.map_append,List.map_cons,List.count_append,List.count_cons_self] at once
      have unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val := by
        intro d hd equal
        have same : d.index = c.index := Fin.ext equal
        have found : c.index ∈ (back ++ front).map Crossing.index := List.mem_map.mpr ⟨d,hd,same⟩
        have pos := List.count_pos_iff.mpr found
        simp only [List.map_append,List.count_append] at pos
        omega
      obtain ⟨⟨cut,bound⟩,s⟩ := c
      dsimp only at unique
      generalize size : n-(cut+1) = high
      have total : n = cut+high+1 := by omega
      subst n
      exact length_eq_gaps_at_cut front back s unique (ih cut (by omega)) (ih high (by omega)) uniform localTwists knot unit
    · have empty : w = [] := by
        apply Classical.byContradiction
        intro nonempty
        apply jones_ne_one w uniform _ nonempty unit
        intro r c atCrossing
        have member := List.mem_map_of_mem (f := Crossing.index) (List.mem_of_getElem? atCrossing)
        have positive := List.count_pos_iff.mpr member
        have twice : 2 ≤ (w.map Crossing.index).count c.index := by
          have notOnce : (w.map Crossing.index).count c.index ≠ 1 := fun h => singleton ⟨c.index,h⟩
          omega
        exact (neighbor_or_isolated w localTwists atCrossing twice).imp id (fun h => ⟨twice,h⟩)
      subst w
      have full := MinimalBraid.usesEveryGenerator_of_knot [] knot
      cases n with
      | zero => rfl
      | succ _ => exact (List.not_mem_nil (full 0)).elim

/-- Jones detection for homogeneous knot braids whose repeated crossings
are supported by an identical neighbor or an isolated cap gap. -/
theorem detectsUnknot_of_local_twists (w : BraidWord n) (uniform : HomogeneousGenerators w)
    (localTwists : LocalTwists w) (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    IsUnknot ⟨n,w⟩ :=
  MinimalBraid.isUnknot_of_knot_length w knot (length_eq_gaps_of_unit w uniform localTwists knot unit)

end Jones.AdjacentTwistAdequacy
