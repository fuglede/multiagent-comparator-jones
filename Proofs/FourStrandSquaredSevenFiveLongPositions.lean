import Proofs.FourStrandSquaredSevenOneUnitDetection
import Proofs.FourStrandSquaredSevenFiveLongAdjacentZero
import Proofs.FourStrandSquaredSevenFiveLongAdjacentOne
import Proofs.FourStrandSquaredSevenFiveLongAdjacentTwo
import Proofs.FourStrandSquaredSevenFiveLongTerminalZero
import Proofs.FourStrandSquaredSevenFiveLongTerminalOne
import Proofs.FourStrandSquaredSevenFiveLongTerminalTwo

/-! The two single squares in a five-longer-run seed lie in the prefix
and are separated by a longer run. -/

namespace Jones.TL₄.FoldKernelTransfer

private theorem terminal_pair_check (i : Fin 7) (early : i.val ≤ 2) :
    sevenFiveLongPairCheck i 6 = true := by
  have positions : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases positions with rfl | rfl | rfl
  · exact sevenFiveLongPairCheck_0_6
  · exact sevenFiveLongPairCheck_1_6
  · exact sevenFiveLongPairCheck_2_6

private theorem adjacent_prefix_pair_check (i j : Fin 7) (early : i.val ≤ 2)
    (adjacent : j.val = i.val+1) : sevenFiveLongPairCheck i j = true := by
  have positions : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) := by omega
  rcases positions with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact sevenFiveLongPairCheck_0_1
  · exact sevenFiveLongPairCheck_1_2
  · exact sevenFiveLongPairCheck_2_3

/-- Reverse the first six position indices and fix the terminal index. -/
def sevenSquaredPrefixReflection (k : Fin 7) : Fin 7 :=
  if k.val < 6 then ⟨5-k.val,by omega⟩ else k

private theorem reflection_val (k : Fin 7) (inPrefix : k.val < 6) :
    (sevenSquaredPrefixReflection k).val = 5-k.val := by
  simp [sevenSquaredPrefixReflection,inPrefix]

@[simp] theorem sevenSquaredPrefixReflection_involutive (k : Fin 7) :
    sevenSquaredPrefixReflection (sevenSquaredPrefixReflection k) = k := by
  by_cases inPrefix : k.val < 6
  · have reflected := reflection_val k inPrefix
    apply Fin.ext
    rw [reflection_val _ (by omega),reflected]
    omega
  · simp [sevenSquaredPrefixReflection,inPrefix]

/-- Prefix duality preserves run lengths at the reflected positions. -/
theorem sevenSquaredPrefixReflection_copies (a b c d e f g : KernelRun) (k : Fin 7) :
    ((#v[f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g])[k.val]).copies =
      ((#v[a,b,c,d,e,f,g])[(sevenSquaredPrefixReflection k).val]).copies := by
  have positions : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Nonempty runs remain nonempty under prefix duality. -/
theorem sevenSquaredPrefixReflection_positive (a b c d e f g : KernelRun)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies) :
    ∀ r ∈ [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g], 0 < r.copies := by
  intro r mem
  change r ∈ ([a,b,c,d,e,f].reverse.map KernelRun.dual)++[g] at mem
  rcases List.mem_append.mp mem with reflected | last
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp reflected
    exact positive s (List.mem_append_left [g] (List.mem_reverse.mp hs))
  · have eq : r = g := by simpa using last
    subst r
    exact positive g (by simp)

/-- Prefix duality transports the two specified single-square positions. -/
theorem sevenSquaredPrefixReflection_fiveLong_bounds (a b c d e f g : KernelRun) (i j : Fin 7)
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = i ∨ k = j then r.copies = 1 else 3 ≤ r.copies) (k : Fin 7) :
    let r := (#v[f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g])[k.val]
    if k = sevenSquaredPrefixReflection i ∨ k = sevenSquaredPrefixReflection j then
      r.copies = 1 else 3 ≤ r.copies := by
  let reflect := sevenSquaredPrefixReflection
  have mapped (t : Fin 7) : k = reflect t ↔ reflect k = t := by
    constructor <;> intro eq <;> simpa [reflect] using congrArg reflect eq
  change if k = reflect i ∨ k = reflect j then _ else _
  simp only [sevenSquaredPrefixReflection_copies, mapped]
  exact bounds (reflect k)

private theorem reflected_pair_excluded
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient)
    (i j : Fin 7)
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = i ∨ k = j then r.copies = 1 else 3 ≤ r.copies)
    (checked : sevenFiveLongPairCheck (sevenSquaredPrefixReflection i) (sevenSquaredPrefixReflection j) = true) :
    False := by
  let reflect := sevenSquaredPrefixReflection
  let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
  have reflectedUnit := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
  exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_pair_check
    seed f.dual e.dual d.dual c.dual b.dual a.dual g
    (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
    (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
    (sevenSquaredPrefixReflection_positive a b c d e f g positive) rfl (reflect i) (reflect j)
    (sevenSquaredPrefixReflection_fiveLong_bounds a b c d e f g i j bounds) checked reflectedUnit

/-- In a unit-Jones first-to-first seed with five longer runs, the other
two runs are single squares at nonconsecutive positions in the first six. -/
theorem squared_first_seven_unitJones_fiveLong_unit_positions
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 5)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    ∃ i j : Fin 7, i.val+1 < j.val ∧ j.val < 6 ∧
      ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
        if k = i ∨ k = j then r.copies = 1 else 3 ≤ r.copies := by
  let r := fun k : Fin 7 => (#v[a,b,c,d,e,f,g])[k.val]
  let indices := List.finRange 7
  let longer := fun k : Fin 7 => decide (2 < (r k).copies)
  let single := fun k : Fin 7 => (r k).copies == 1
  let short := indices.filter fun k => ¬ longer k
  have runList : indices.map r = [a,b,c,d,e,f,g] := rfl
  have alt : Alternating a [b,c,d,e,f,g] :=
    .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
      (.next (by simp [hd,he]) (.next (by simp [he,hf]) (.next (by simp [hf,hg]) .last)))))
  have units := seven_alternating_squared_runs_unitCount_of_unitJones v a b c d e f g alt positive factor unit
  have unitCount : 2 ≤ (indices.filter single).length := by
    rw [← List.length_map r]
    change 2 ≤ ((indices.filter ((fun s : KernelRun => s.copies == 1) ∘ r)).map r).length
    rw [← List.filter_map,runList]
    exact units
  have longCount : (indices.filter longer).length = 5 := by
    rw [← List.length_map r]
    change ((indices.filter ((fun s : KernelRun => decide (2 < s.copies)) ∘ r)).map r).length = 5
    rw [← List.filter_map,runList]
    exact count
  have shortLen : short.length = 2 := by
    have parts := List.length_eq_countP_add_countP longer (l := indices)
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter,longCount] at parts
    change indices.length = 5+short.length at parts
    have total : indices.length = 7 := rfl
    omega
  have subset : List.Sublist (indices.filter single) short := by
    have both : short.filter single = indices.filter single := by
      unfold short
      rw [List.filter_filter]
      apply List.filter_congr
      intro k _
      by_cases one : (r k).copies = 1
      · simp [single,longer,one]
      · simp [single,one]
    rw [← both]
    exact List.filter_sublist
  have same := subset.eq_of_length_le (by omega : short.length ≤ (indices.filter single).length)
  have pair : ∃ i j : Fin 7, short = [i,j] := by
    obtain _ | ⟨i, _ | ⟨j, rest⟩⟩ := short
    all_goals simp at shortLen
    exact ⟨i,j,by simp [shortLen]⟩
  obtain ⟨i,j,pair⟩ := pair
  have increasing : i < j := by
    have sorted : List.Pairwise (· < ·) short :=
      (List.pairwise_lt_finRange 7).sublist List.filter_sublist
    simpa [pair] using sorted
  have bounds (k : Fin 7) : if k = i ∨ k = j then (r k).copies = 1 else 3 ≤ (r k).copies := by
    by_cases small : k = i ∨ k = j
    · have mem : k ∈ short := by simpa [pair] using small
      rw [← same] at mem
      simpa [ite_eq_left small,single] using (List.mem_filter.mp mem).2
    · have absent : k ∉ short := by simpa [pair] using small
      have many : 2 < (r k).copies := by
        apply Classical.byContradiction
        intro few
        exact absent (List.mem_filter.mpr ⟨List.mem_finRange k,by simp [longer,few]⟩)
      rw [ite_eq_right small]
      omega
  have excluded (proof : sevenFiveLongPairCheck i j = true) : False :=
    normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_pair_check
      v a b c d e f g ha hb hc hd he hf hg positive factor i j bounds proof unit
  have inPrefix : j.val < 6 := by
    apply Classical.byContradiction
    intro tooLate
    have final : j = 6 := by omega
    subst j
    by_cases early : i.val ≤ 2
    · exact excluded (terminal_pair_check i early)
    · apply reflected_pair_excluded v a b c d e f g ha hb hc hd he hf hg positive factor unit i 6 bounds
      change sevenFiveLongPairCheck (sevenSquaredPrefixReflection i) 6 = true
      exact terminal_pair_check _ (by rw [reflection_val i (by omega)]; omega)
  have gap : i.val+1 < j.val := by
    apply Classical.byContradiction
    intro tooClose
    by_cases early : i.val ≤ 2
    · exact excluded (adjacent_prefix_pair_check i j early (by omega))
    · apply reflected_pair_excluded v a b c d e f g ha hb hc hd he hf hg positive factor unit j i
        (fun k => by simpa only [or_comm] using bounds k)
      apply adjacent_prefix_pair_check
      · rw [reflection_val j inPrefix]
        omega
      · rw [reflection_val j inPrefix,reflection_val i (by omega)]
        omega
  exact ⟨i,j,gap,inPrefix,bounds⟩

/-- Representatives for the remaining pairs of zero-based single-square positions. -/
def sevenFiveLongUnitPositionRepresentatives : List (Fin 7 × Fin 7) :=
  [(0,2),(0,3),(0,4),(0,5),(1,3),(1,4)]

/-- Every remaining pair or its prefix reflection is a representative. -/
theorem sevenFiveLongUnitPosition_representative (i j : Fin 7)
    (gap : i.val+1 < j.val) (inPrefix : j.val < 6) :
    (i,j) ∈ sevenFiveLongUnitPositionRepresentatives ∨
      (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ∈
        sevenFiveLongUnitPositionRepresentatives := by
  revert i j
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
