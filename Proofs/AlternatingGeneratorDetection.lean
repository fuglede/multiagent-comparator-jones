import Proofs.AlternatingGeneratorAdequacy
import Proofs.SingletonCutUnitFactors
import Proofs.MinimalBraid

/-!
# Jones detects alternating-generator knot braids

Singleton cuts preserve the order and signs in each interval.
Two-sided adequacy excludes every nonempty interval with no
singleton. The resulting unit Jones word has each index once.
-/

namespace Jones.AlternatingGeneratorSigns

open SingletonCut ExactEvaluator SparseLaurent

private theorem lift_val (offset : Nat) (fits : offset+k ≤ n) (c : Crossing k) :
    (liftCrossing offset fits c).index.val = c.index.val+offset := rfl

private theorem alternating_of_lift_sub {w : BraidWord n} {v : BraidWord k}
    (alternate : AlternatingGeneratorSigns w) (offset : Nat) (fits : offset+k ≤ n)
    (sub : ∀ c ∈ v, liftCrossing offset fits c ∈ w) : AlternatingGeneratorSigns v := by
  constructor
  · intro a ha b hb eq
    have same : (liftCrossing offset fits a).index = (liftCrossing offset fits b).index :=
      Fin.ext (by simp [lift_val,eq])
    exact alternate.uniform _ (sub a ha) _ (sub b hb) same
  · intro a ha b hb adjacent
    have still : (liftCrossing offset fits a).index.val+1 = (liftCrossing offset fits b).index.val ∨
        (liftCrossing offset fits b).index.val+1 = (liftCrossing offset fits a).index.val := by
      simp only [lift_val]
      omega
    exact alternate.opposite _ (sub a ha) _ (sub b hb) still

private theorem lift_nodup (offset : Nat) (fits : offset+k ≤ n) (v : BraidWord k)
    (distinct : (v.map Crossing.index).Nodup) : ((v.map (liftCrossing offset fits)).map Crossing.index).Nodup := by
  simp only [List.map_map,List.Nodup] at distinct ⊢
  apply List.pairwise_map.mpr
  exact (List.pairwise_map.mp distinct).imp (by
    intro a b different equal
    have eq := congrArg Fin.val equal
    change (liftCrossing offset fits a).index.val = (liftCrossing offset fits b).index.val at eq
    simp only [lift_val] at eq
    exact different (Fin.ext (by omega)))

private theorem partition_perm (cut : Nat) (rest : BraidWord n)
    (missing : ∀ c ∈ rest, c.index.val ≠ cut) :
    rest.Perm (GeneratorCut.lower cut rest ++ GeneratorCut.upper cut rest) := by
  induction rest with
  | nil => exact .nil
  | cons c rest ih =>
    have grouped := ih (fun d hd => missing d (List.mem_cons_of_mem _ hd))
    by_cases lower : c.index.val < cut
    · have notUpper : ¬ cut < c.index.val := by omega
      simpa [GeneratorCut.lower,GeneratorCut.upper,lower,notUpper] using grouped.cons c
    · have ne := missing c List.mem_cons_self
      have upper : cut < c.index.val := by omega
      simpa [GeneratorCut.lower,GeneratorCut.upper,lower,upper] using
        (grouped.cons c).trans (List.perm_middle
          (a := c) (l₁ := GeneratorCut.lower cut rest) (l₂ := GeneratorCut.upper cut rest)).symm

private theorem grouped_nodup (s : Sign) (low : BraidWord left) (high : BraidWord right)
    (lowDistinct : (low.map Crossing.index).Nodup) (highDistinct : (high.map Crossing.index).Nodup) :
    ((word s low high).map Crossing.index).Nodup := by
  let lowIndices := (low.map (liftCrossing 0 (by omega : 0+left ≤ left+right+1))).map Crossing.index
  let highIndices := (high.map (liftCrossing (left+1) (by omega : left+1+right ≤ left+right+1))).map Crossing.index
  have lowBound : ∀ i ∈ lowIndices, i.val < left := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    simp only [lift_val,Nat.add_zero]
    exact a.index.isLt
  have highBound : ∀ i ∈ highIndices, left < i.val := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    rw [lift_val]
    omega
  have out : seam left right ∉ lowIndices ++ highIndices := by
    intro h
    rcases List.mem_append.mp h with l | r
    · exact Nat.lt_irrefl left (lowBound _ l)
    · exact Nat.lt_irrefl left (highBound _ r)
  have apart : ∀ i ∈ lowIndices, ∀ j ∈ highIndices, i ≠ j := by
    intro i hi j hj eq
    rw [eq] at hi
    have left := lowBound _ hi
    have right := highBound _ hj
    omega
  simp only [word,List.map_cons,List.map_append]
  change (seam left right :: (lowIndices ++ highIndices)).Nodup
  exact List.nodup_cons.mpr ⟨out,List.nodup_append.mpr
    ⟨lift_nodup 0 _ low lowDistinct,lift_nodup (left+1) _ high highDistinct,apart⟩⟩

private abbrev DetectionProperty (n : Nat) : Prop :=
  ∀ w : BraidWord n, AlternatingGeneratorSigns w → IsKnot ⟨n,w⟩ →
    jonesCoefficient ⟨n,w⟩ = oneCoefficient → (w.map Crossing.index).Nodup

private theorem distinct_at_cut (front back : BraidWord (left+right+1)) (s : Sign)
    (unique : ∀ c ∈ back ++ front, c.index.val ≠ left)
    (smallerLeft : DetectionProperty left) (smallerRight : DetectionProperty right) :
    let w := front ++ ⟨seam left right,s⟩ :: back
    AlternatingGeneratorSigns w → IsKnot ⟨left+right+1,w⟩ →
      jonesCoefficient ⟨left+right+1,w⟩ = oneCoefficient → (w.map Crossing.index).Nodup := by
  dsimp only
  intro alternate knot unit
  obtain ⟨low,high,lowPart,highPart,_,knotFactors,product⟩ := factor_with_parts front back s unique
  obtain ⟨kl,kh⟩ := knotFactors knot
  have ⟨lu,hu⟩ := unit_factors_of_convolution_one kl kh
    (funext fun e => (product e).symm.trans (congrFun unit e))
  have inRest (c : Crossing (left+right+1)) (hc : c ∈ back ++ front) :
      c ∈ front ++ ⟨seam left right,s⟩ :: back := by
    rcases List.mem_append.mp hc with backMem | frontMem
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ backMem)
    · exact List.mem_append_left _ frontMem
  have lowAlt := alternating_of_lift_sub alternate 0 (by omega) (v := low) (by
    intro c hc
    apply inRest
    have h := List.mem_map_of_mem (f := liftCrossing 0 (by omega : 0+left ≤ left+right+1)) hc
    rw [lowPart] at h
    exact (List.mem_filter.mp h).1)
  have highAlt := alternating_of_lift_sub alternate (left+1) (by omega) (v := high) (by
    intro c hc
    apply inRest
    have h := List.mem_map_of_mem (f := liftCrossing (left+1) (by omega : left+1+right ≤ left+right+1)) hc
    rw [highPart] at h
    exact (List.mem_filter.mp h).1)
  let c : Crossing (left+right+1) := ⟨seam left right,s⟩
  have cut : (front ++ c :: back).Perm (c :: (back ++ front)) := by
    simpa only [List.cons_append] using (List.perm_append_comm (l₁ := front) (l₂ := c :: back))
  have partition := (partition_perm left (back ++ front) unique).cons c
  have grouped : (front ++ c :: back).Perm (word s low high) := by
    simpa only [word,c,lowPart,highPart] using cut.trans partition
  exact (grouped.map Crossing.index).nodup_iff.mpr
    (grouped_nodup s low high (smallerLeft low lowAlt kl lu) (smallerRight high highAlt kh hu))

/-- In a unit-Jones knot braid with alternating generator signs, no
generator repeats. -/
theorem distinct_indices_of_unit (w : BraidWord n) (alternate : AlternatingGeneratorSigns w)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    (w.map Crossing.index).Nodup := by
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
      exact distinct_at_cut front back s unique
        (ih cut (by omega)) (ih high (by omega)) alternate knot unit
    · by_cases empty : w = []
      · simp [empty]
      · exact (nonunit_of_no_singletons w alternate (fun i once => singleton ⟨i,once⟩) empty unit).elim

/-- The exact Jones polynomial detects the unknot for knot braids with
alternating signs on adjacent generators, at arbitrary width and length. -/
theorem detectsUnknot_of_alternating_generator_signs (w : BraidWord n) (alternate : AlternatingGeneratorSigns w)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  have used := MinimalBraid.usesEveryGenerator_of_knot w knot
  have same := (List.perm_ext_iff_of_nodup (distinct_indices_of_unit w alternate knot unit)
    (List.nodup_finRange n)).mpr (fun i => ⟨fun _ => List.mem_finRange i,fun _ => used i⟩)
  have length := same.length_eq
  simp only [List.length_map,List.length_finRange] at length
  exact MinimalBraid.isUnknot_of_coverage_length w used length

end Jones.AlternatingGeneratorSigns
