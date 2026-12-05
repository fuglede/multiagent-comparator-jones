import Proofs.CyclicTwistAdequacy
import Proofs.SingletonCutUnitFactors
import Proofs.MinimalBraid

/-! Clear cyclic repeats survive singleton cuts and yield Jones detection. -/

namespace Jones.CyclicTwistAdequacy

open AdjacentTwistAdequacy SingletonCut

/-- Each occurrence of a repeated generator has a clear arc to an equal
crossing in the cyclic word. -/
def CyclicTwists (w : BraidWord n) : Prop :=
  ∀ (front : BraidWord n) c (back : BraidWord n), w = front ++ c :: back →
    2 ≤ (w.map Crossing.index).count c.index → HasClearRepeat c (back ++ front)

private theorem clearRepeat_of_filter {c : Crossing n} {rest : BraidWord n} (p : Crossing n → Bool)
    (keep : p c = true) (h : HasClearRepeat c rest) : HasClearRepeat c (rest.filter p) := by
  obtain ⟨before,after,split,clear⟩ := h
  refine ⟨before.filter p,after.filter p,by simp [split,keep],?_⟩
  exact clear.imp (fun all d hd => all d (List.mem_filter.mp hd).1)
    (fun all d hd => all d (List.mem_filter.mp hd).1)

private theorem cyclicTwists_of_filter (w : BraidWord n) (twists : CyclicTwists w)
    (p : Crossing n → Bool) : CyclicTwists (w.filter p) := by
  intro front c back split repeated
  have sub := ((List.filter_sublist (p := p) (l := w)).map Crossing.index).count_le c.index
  obtain ⟨before,rest,all,filteredBefore,filteredRest⟩ := List.filter_eq_append_iff.mp split
  obtain ⟨skipped,after,restSplit,absent,keep,filteredAfter⟩ := List.filter_eq_cons_iff.mp filteredRest
  have skip : skipped.filter p = [] := List.filter_eq_nil_iff.mpr absent
  have grouped : w = (before ++ skipped) ++ c :: after := by rw [all,restSplit,List.append_assoc]
  have hasRepeat := clearRepeat_of_filter p keep (twists _ c _ grouped (by omega))
  simpa [filteredAfter,filteredBefore,skip] using hasRepeat

private theorem cyclicTwists_of_rotate_delete (front back : BraidWord n) (cut : Crossing n)
    (twists : CyclicTwists (front ++ cut :: back))
    (unique : ∀ c ∈ back ++ front, c ≠ cut) : CyclicTwists (back ++ front) := by
  intro before c after split repeated
  let keep := fun a : Crossing n => decide (a ≠ cut)
  have keepC : keep c = true := by simp [keep,unique c (by simp [split])]
  have keepBefore : before.filter keep = before := List.filter_eq_self.mpr (by
    intro d hd
    exact decide_eq_true (unique d (by rw [split]; exact List.mem_append_left _ hd)))
  have keepAfter : after.filter keep = after := List.filter_eq_self.mpr (by
    intro d hd
    exact decide_eq_true (unique d (by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd))))
  have repeatOrig : 2 ≤ ((front ++ cut :: back).map Crossing.index).count c.index := by
    simp only [List.map_append,List.map_cons,List.count_append,List.count_cons] at repeated ⊢
    omega
  have fromFront (head : BraidWord n) (pre : before = back ++ head) (post : front = head ++ c :: after) :
      HasClearRepeat c (after ++ before) := by
    have part : front ++ cut :: back = head ++ c :: (after ++ cut :: back) := by simp [post,List.append_assoc]
    have hasRepeat := clearRepeat_of_filter keep keepC (twists _ _ _ part repeatOrig)
    have arc : ((after ++ cut :: back) ++ head).filter keep = (after ++ before).filter keep := by
      simp [pre,keep,List.append_assoc]
    rwa [arc,List.filter_append,keepAfter,keepBefore] at hasRepeat
  rcases List.append_eq_append_iff.mp split with ⟨head,pre,post⟩ | ⟨tail,pre,post⟩
  · exact fromFront head pre post
  · cases tail with
    | nil => exact fromFront [] (by simp [pre]) (by simpa using post.symm)
    | cons d tail =>
      have eq := List.cons.inj (by simpa only [List.cons_append] using post)
      obtain ⟨rfl,rfl⟩ := eq
      have part : front ++ cut :: back = (front ++ cut :: before) ++ c :: tail := by
        simp [pre,List.append_assoc]
      have hasRepeat := clearRepeat_of_filter keep keepC (twists _ _ _ part repeatOrig)
      have arc : (tail ++ (front ++ cut :: before)).filter keep = ((tail ++ front) ++ before).filter keep := by
        simp [keep,List.append_assoc]
      rwa [arc,List.filter_append (tail ++ front),keepAfter,keepBefore] at hasRepeat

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

private theorem clearRepeat_of_lift {c : Crossing k} {rest : BraidWord k} (offset : Nat) (fits : offset+k ≤ n)
    (h : HasClearRepeat (liftCrossing offset fits c) (rest.map (liftCrossing offset fits))) :
    HasClearRepeat c rest := by
  let lift := liftCrossing offset fits
  obtain ⟨before,after,split,clear⟩ := h
  obtain ⟨low,tail,all,lowMap,tailMap⟩ := List.map_eq_append_iff.mp split
  cases tail with
  | nil => simp at tailMap
  | cons d high =>
    have eq := List.cons.inj (by simpa only [List.map_cons] using tailMap)
    have dc := lift_injective offset fits eq.1
    subst d
    have clearPart (part : BraidWord k) (allClear : ∀ a ∈ part.map lift, Clears (lift c) a) :
        ∀ a ∈ part, Clears c a := by
      intro a ha
      have far := allClear (lift a) (List.mem_map_of_mem ha)
      rcases far with other | far
      · exact .inl other
      · apply Or.inr
        change c.index.val+offset+1 < a.index.val+offset ∨ a.index.val+offset+1 < c.index.val+offset at far
        omega
    refine ⟨low,high,all,?_⟩
    rw [← lowMap,← eq.2] at clear
    exact clear.imp (clearPart low) (clearPart high)

private theorem cyclicTwists_of_lift (w : BraidWord k) (offset : Nat) (fits : offset+k ≤ n)
    (twists : CyclicTwists (w.map (liftCrossing offset fits))) : CyclicTwists w := by
  intro front c back split repeated
  let lift := liftCrossing offset fits
  have liftedSplit : w.map lift = front.map lift ++ lift c :: back.map lift := by simp [split]
  let indices (i : Fin k) : Fin n := (lift ⟨i,.positive⟩).index
  have count := List.count_le_count_map (l := w.map Crossing.index) (f := indices) (x := c.index)
  have liftedCount : 2 ≤ ((w.map lift).map Crossing.index).count (lift c).index := by
    apply Nat.le_trans repeated
    simp only [List.map_map] at count ⊢
    exact count
  apply clearRepeat_of_lift offset fits
  rw [List.map_append]
  exact twists _ _ _ liftedSplit liftedCount

private theorem length_eq_gaps_at_cut (front back : BraidWord (left+right+1)) (s : Sign)
    (unique : ∀ c ∈ back ++ front, c.index.val ≠ left)
    (smallerLeft : ∀ w : BraidWord left, HomogeneousGenerators w → CyclicTwists w → IsKnot ⟨left,w⟩ →
      jonesCoefficient ⟨left,w⟩ = oneCoefficient → w.length = left)
    (smallerRight : ∀ w : BraidWord right, HomogeneousGenerators w → CyclicTwists w → IsKnot ⟨right,w⟩ →
      jonesCoefficient ⟨right,w⟩ = oneCoefficient → w.length = right) :
    let w := front ++ ⟨seam left right,s⟩ :: back
    HomogeneousGenerators w → CyclicTwists w → IsKnot ⟨left+right+1,w⟩ →
      jonesCoefficient ⟨left+right+1,w⟩ = oneCoefficient → w.length = left+right+1 := by
  dsimp only
  intro uniform localTwists knot unit
  obtain ⟨low,high,lowPart,highPart,_,knotFactors,product⟩ := factor_with_parts front back s unique
  obtain ⟨kl,kh⟩ := knotFactors knot
  obtain ⟨lu,hu⟩ := unit_factors_of_convolution_one kl kh
    (funext fun e => (product e).symm.trans (congrFun unit e))
  have rotated := cyclicTwists_of_rotate_delete front back ⟨seam left right,s⟩ localTwists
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
  have lowTwists : CyclicTwists low := cyclicTwists_of_lift low 0 (by omega : 0+left ≤ left+right+1) (by
    rw [lowPart]
    exact cyclicTwists_of_filter _ rotated _)
  have highTwists : CyclicTwists high := cyclicTwists_of_lift high (left+1) (by omega : left+1+right ≤ left+right+1) (by
    rw [highPart]
    exact cyclicTwists_of_filter _ rotated _)
  have lowLen := smallerLeft low lowUniform lowTwists kl lu
  have highLen := smallerRight high highUniform highTwists kh hu
  have lowMap := congrArg List.length lowPart
  have highMap := congrArg List.length highPart
  have parts := (GeneratorCut.partition_perm left (back ++ front) unique).length_eq
  simp only [List.length_map] at lowMap highMap
  simp only [List.length_append,List.length_cons] at parts ⊢
  omega

/-- A homogeneous unit-Jones knot with the clear cyclic repeat condition has minimum
word length. Singleton cuts preserve the condition on both factors. -/
theorem length_eq_gaps_of_unit (w : BraidWord n) (uniform : HomogeneousGenerators w) (localTwists : CyclicTwists w)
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
        have adequate (base : Bool) : Khovanov.Adequacy.IsAdequateAt ⟨n,w⟩ base := by
          apply adequate_corner w uniform base
          intro front c back split _
          apply localTwists front c back split
          have member : c.index ∈ w.map Crossing.index := List.mem_map_of_mem (by simp [split])
          have positive := List.count_pos_iff.mpr member
          have notOnce : (w.map Crossing.index).count c.index ≠ 1 := fun h => singleton ⟨c.index,h⟩
          omega
        exact nonempty (Khovanov.Adequacy.word_eq_nil_of_jones_unit _
          (Khovanov.Adequacy.hasSaddleBound _) (adequate false) (adequate true) unit)
      subst w
      have full := MinimalBraid.usesEveryGenerator_of_knot [] knot
      cases n with
      | zero => rfl
      | succ _ => exact (List.not_mem_nil (full 0)).elim

/-- Jones detection for homogeneous knot braids with clear cyclic repeats. -/
theorem detectsUnknot_of_cyclic_twists (w : BraidWord n) (uniform : HomogeneousGenerators w)
    (localTwists : CyclicTwists w) (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    IsUnknot ⟨n,w⟩ :=
  MinimalBraid.isUnknot_of_knot_length w knot (length_eq_gaps_of_unit w uniform localTwists knot unit)

end Jones.CyclicTwistAdequacy
