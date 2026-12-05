import Proofs.PositiveJonesLeading
import Proofs.JonesCrossingSkein
import Proofs.NearMinimumJonesDetection
import Proofs.SingletonCutUnitFactors
import Proofs.BraidMirror
import Proofs.ThreeStrandDetection

/-!
# Jones detection with at most one crossing of the minority sign

If the exceptional crossing has another occurrence of its generator,
the skein relation determines one coefficient from the leading two
positive-braid coefficients. If its generator occurs once, the
singleton cut yields two positive words with unit Jones polynomial.
-/

namespace Jones

open CoxeterBraid PositiveJonesLeading SingletonCut

private theorem eq_positiveWord (w : BraidWord n) (positive : ∀ c ∈ w, c.sign = .positive) :
    w = positiveWord (w.map Crossing.index) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨index,sign⟩ := c
    have hs : sign = .positive := positive _ List.mem_cons_self
    subst sign
    exact congrArg (⟨index,.positive⟩ :: ·) (ih (fun c hc => positive c (List.mem_cons_of_mem _ hc)))

private theorem positive_top_ne_zero (w : BraidWord n) (positive : ∀ c ∈ w, c.sign = .positive) :
    jonesCoefficient ⟨n,w⟩ (topExponent n w.length) ≠ 0 := by
  have h := top_coefficient (w.map Crossing.index)
  rw [← eq_positiveWord w positive,List.length_map] at h
  rw [h]
  apply Int.mul_ne_zero
  · unfold Khovanov.paritySign
    split <;> decide
  · exact Int.pow_ne_zero (by decide)

private theorem positive_length_of_unit (w : BraidWord n) (positive : ∀ c ∈ w, c.sign = .positive)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : w.length = n := by
  have nonzero := positive_top_ne_zero w positive
  rw [unit] at nonzero
  have exp : topExponent n w.length = 0 := by
    apply Classical.byContradiction
    intro h
    exact nonzero (by simp [oneCoefficient,h])
  unfold topExponent at exp
  omega

private theorem positive_next_zero (w : BraidWord n) (positive : ∀ c ∈ w, c.sign = .positive)
    (full : MinimalBraid.UsesEveryGenerator w) :
    jonesCoefficient ⟨n,w⟩ (topExponent n w.length-4) = 0 := by
  have h := next_coefficient_zero_of_full_support (w.map Crossing.index) full
  rwa [← eq_positiveWord w positive,List.length_map] at h

private theorem detect_at_singleton (front back : BraidWord (left+right+1))
    (positive : ∀ c ∈ back ++ front, c.sign = .positive)
    (unique : ∀ c ∈ back ++ front, c.index.val ≠ left)
    (knot : IsKnot ⟨left+right+1,front ++ ⟨seam left right,.negative⟩ :: back⟩)
    (unit : jonesCoefficient ⟨left+right+1,front ++ ⟨seam left right,.negative⟩ :: back⟩ = oneCoefficient) :
    IsUnknot ⟨left+right+1,front ++ ⟨seam left right,.negative⟩ :: back⟩ := by
  obtain ⟨low,high,lowPart,highPart,_,knotFactors,product⟩ :=
    factor_with_parts front back .negative unique
  obtain ⟨kl,kh⟩ := knotFactors knot
  obtain ⟨lu,hu⟩ := unit_factors_of_convolution_one kl kh
    (funext fun e => (product e).symm.trans (congrFun unit e))
  have lowLength := positive_length_of_unit low (fun c hc => by
    let lift := liftCrossing 0 (by omega : 0+left ≤ left+right+1)
    have mem : lift c ∈ low.map lift := List.mem_map_of_mem hc
    rw [lowPart] at mem
    exact positive _ (List.mem_filter.mp mem).1) lu
  have highLength := positive_length_of_unit high (fun c hc => by
    let lift := liftCrossing (left+1) (by omega : left+1+right ≤ left+right+1)
    have mem : lift c ∈ high.map lift := List.mem_map_of_mem hc
    rw [highPart] at mem
    exact positive _ (List.mem_filter.mp mem).1) hu
  have lowPartLength := congrArg List.length lowPart
  have highPartLength := congrArg List.length highPart
  simp only [List.length_map] at lowPartLength highPartLength
  have partLength := (GeneratorCut.partition_perm left (back ++ front) unique).length_eq
  apply MinimalBraid.isUnknot_of_knot_length _ knot
  simp only [List.length_append,List.length_cons] at partLength ⊢
  omega

private theorem detects_with_negative (front back : BraidWord n) (i : Fin n)
    (positive : ∀ c ∈ front ++ back, c.sign = .positive)
    (knot : IsKnot ⟨n,front ++ ⟨i,.negative⟩ :: back⟩)
    (unit : jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ = oneCoefficient) :
    IsUnknot ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ := by
  by_cases used : i ∈ (front ++ back).map Crossing.index
  · let changed := front ++ ⟨i,.positive⟩ :: back
    have allChanged : ∀ c ∈ changed, c.sign = .positive := by
      intro c hc
      rcases List.mem_append.mp hc with left | right
      · exact positive _ (List.mem_append_left _ left)
      · rcases List.mem_cons.mp right with rfl | inBack
        · rfl
        · exact positive _ (List.mem_append_right _ inBack)
    have full := MinimalBraid.usesEveryGenerator_of_knot _ knot
    have fullChanged : MinimalBraid.UsesEveryGenerator changed := by
      intro j
      simpa only [changed,List.map_append,List.map_cons] using full j
    have fullDeleted : MinimalBraid.UsesEveryGenerator (front ++ back) := by
      intro j
      have present := full j
      simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons] at present used ⊢
      rcases present with inFront | equal | inBack
      · exact .inl inFront
      · simpa only [equal] using used
      · exact .inr inBack
    let highest := topExponent n changed.length
    have deletedTop : topExponent n (front ++ back).length = highest+2 := by
      simp only [highest,changed,topExponent,List.length_append,List.length_cons]
      omega
    have deletedNext : topExponent n (front ++ back).length-4 = highest-2 := by omega
    have nz := positive_top_ne_zero (front ++ back) positive
    rw [deletedTop] at nz
    have gone := positive_next_zero (front ++ back) positive fullDeleted
    rw [deletedNext] at gone
    have skein := jonesCoefficient_skein front back i highest
    have switched := positive_next_zero changed allChanged fullChanged
    change jonesCoefficient ⟨n,changed⟩ (highest-4) -
      jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ (highest+4) = _ at skein
    rw [switched,unit,gone] at skein
    have exp : highest+4 = 0 := by
      apply Classical.byContradiction
      intro h
      apply nz
      simpa [oneCoefficient,h] using skein.symm
    apply detectsUnknot_of_length_le_gaps_add_two _ knot _ unit
    simp only [highest,changed,topExponent,List.length_append,List.length_cons] at exp
    change (front ++ ⟨i,.negative⟩ :: back).length ≤ n+2
    simp only [List.length_append,List.length_cons]
    omega
  · have unique : ∀ c ∈ back ++ front, c.index.val ≠ i.val := by
      intro c hc equal
      apply used
      exact List.mem_map.mpr ⟨c,List.mem_append.mpr ((List.mem_append.mp hc).elim Or.inr Or.inl),Fin.ext equal⟩
    have rotated : ∀ c ∈ back ++ front, c.sign = .positive := by
      intro c hc
      exact positive c (List.mem_append.mpr ((List.mem_append.mp hc).elim Or.inr Or.inl))
    obtain ⟨cut,bound⟩ := i
    generalize size : n-(cut+1) = high
    have total : n = cut+high+1 := by omega
    subst n
    exact detect_at_singleton front back rotated unique knot unit

/-- The Jones coefficient function detects the unknot for knot braids with
at most one negative crossing, at any width and length. -/
theorem detectsUnknot_of_at_most_one_negative (b : Braid)
    (few : Khovanov.negativeCrossings b.word ≤ 1) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  obtain ⟨n,w⟩ := b
  by_cases positive : ∀ c ∈ w, c.sign = .positive
  · exact Khovanov.Adequacy.detects_for_positive ⟨n,w⟩ positive knot unit
  · simp only [Classical.not_forall] at positive
    obtain ⟨c,hc,sign⟩ := positive
    have negative : c.sign = .negative := by cases h : c.sign <;> simp_all
    obtain ⟨front,back,rfl⟩ := List.append_of_mem hc
    have count : (front.filter fun d => d.sign == .negative).length +
        (back.filter fun d => d.sign == .negative).length ≤ 0 := by
      simp [Khovanov.negativeCrossings,List.filter_append,negative] at few
      omega
    have rest : ∀ d ∈ front ++ back, d.sign = .positive := by
      have empty : ((front ++ back).filter fun d => d.sign == .negative) = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.filter_append,List.length_append]
        exact Nat.eq_zero_of_le_zero count
      intro d hd
      cases ds : d.sign
      · rfl
      · have mem : d ∈ (front ++ back).filter (fun x => x.sign == .negative) :=
          List.mem_filter.mpr ⟨hd,by simp [ds]⟩
        rw [empty] at mem
        exact (List.not_mem_nil mem).elim
    obtain ⟨i,s⟩ := c
    change s = .negative at negative
    subst s
    exact detects_with_negative front back i rest knot unit

/-- A knot braid with unit Jones polynomial has unknot closure if one of
the two crossing signs occurs at most once. -/
theorem detectsUnknot_of_at_most_one_opposite_crossing (b : Braid)
    (few : ∃ s : Sign, (b.word.filter fun c => c.sign == s).length ≤ 1)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  obtain ⟨s,few⟩ := few
  cases s
  · apply (isUnknot_mirror_iff b).mp
    apply detectsUnknot_of_at_most_one_negative b.mirror _ _ _
    · have filterEq : (fun c : Crossing b.gaps => c.mirror.sign == .negative) =
          (fun c => c.sign == .positive) := by
        funext c
        obtain ⟨i,s⟩ := c
        cases s <;> rfl
      simpa only [Khovanov.negativeCrossings,Braid.mirror,List.filter_map,
        List.length_map,Function.comp_def,filterEq] using few
    · simpa only [IsKnot,Braid.mirror,List.map_map,Function.comp_def,Crossing.mirror] using knot
    · funext e
      change jonesCoefficient ⟨b.gaps,b.word.map Crossing.mirror⟩ e = oneCoefficient e
      change jonesCoefficient ⟨b.gaps,b.word.map (fun c => ⟨c.index,c.sign.flip⟩)⟩ e = oneCoefficient e
      rw [ThreeStrand.jonesCoefficient_mirror,unit]
      simp [oneCoefficient]
  · exact detectsUnknot_of_at_most_one_negative b few knot unit

end Jones
