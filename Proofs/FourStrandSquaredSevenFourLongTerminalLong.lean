import Proofs.FourStrandSquaredSevenFourLongTerminalPositions
import Proofs.FourStrandSquaredSevenFourLongEndpointDetection
import Proofs.FourStrandSquaredSevenFourLongShortTerminalDetection
import Proofs.FourStrandSquaredSevenFourLongSecondFourthTerminalDetection
import Proofs.FourStrandSquaredSevenFiveLongSecondFifthComplete

/-! A four-longer-run unit-Jones candidate has a long terminal run. -/

namespace Jones.TL₄.FoldKernelTransfer

private def prefixIndices : List (Fin 7) := [0,1,2,3,4,5]

private theorem prefixIndices_mem (k : Fin 7) : k ∈ prefixIndices ↔ k.val < 6 := by
  revert k
  decide +kernel

private theorem terminal_pair_of_count (a b c d e f g : KernelRun) (gShort : g.copies ≤ 2)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length=4) :
    ∃ i j : Fin 7, i<j ∧ j.val<6 ∧
      ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k ∈ ([i,j,6] : List (Fin 7)) then r.copies ≤ 2 else 3 ≤ r.copies := by
  let r := fun k : Fin 7 => (#v[a,b,c,d,e,f,g])[k.val]
  let longer := fun k : Fin 7 => decide (2 < (r k).copies)
  let short := prefixIndices.filter fun k => !longer k
  have rList : prefixIndices.map r = [a,b,c,d,e,f] := rfl
  have countPrefix : ([a,b,c,d,e,f].filter fun s => 2 < s.copies).length=4 := by
    have split : [a,b,c,d,e,f,g]=[a,b,c,d,e,f]++[g] := rfl
    rw [split,List.filter_append,List.length_append] at count
    have notLong : ¬ 2 < g.copies := by omega
    simpa [notLong] using count
  have longCount : (prefixIndices.filter longer).length=4 := by
    rw [← List.length_map r]
    change ((prefixIndices.filter ((fun s : KernelRun => decide (2 < s.copies)) ∘ r)).map r).length=4
    rw [← List.filter_map,rList]
    exact countPrefix
  have shortLen : short.length=2 := by
    have parts := List.length_eq_countP_add_countP longer (l := prefixIndices)
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter,longCount] at parts
    change 6=4+short.length at parts
    omega
  have pair : ∃ i j : Fin 7, short=[i,j] := by
    obtain _ | ⟨i, _ | ⟨j, rest⟩⟩ := short
    all_goals simp at shortLen
    exact ⟨i,j,by simp [shortLen]⟩
  obtain ⟨i,j,pair⟩ := pair
  have sorted : List.Pairwise (· < ·) short := by
    apply List.Pairwise.sublist List.filter_sublist
    decide +kernel
  have ordered : i < j := by simpa [pair] using sorted
  have info (k : Fin 7) : k ∈ short ↔ k.val<6 ∧ (r k).copies ≤2 := by
    simp [short,longer,prefixIndices_mem]
  have hJ : j.val<6 := ((info j).mp (by simp [pair])).1
  refine ⟨i,j,ordered,hJ,?_⟩
  intro k
  by_cases last : k=6
  · subst k
    have mem : (6:Fin 7) ∈ [i,j,6] := by simp
    simp only [ite_eq_left mem]
    exact gShort
  have earlier : k.val<6 := by omega
  have status : k ∈ ([i,j,6] : List (Fin 7)) ↔ (r k).copies ≤2 := by
    have joint := info k
    rw [pair] at joint
    simpa [last,earlier] using joint
  by_cases small : k ∈ ([i,j,6] : List (Fin 7))
  · simpa only [ite_eq_left small] using status.mp small
  · simp only [ite_eq_right small]
    have big : ¬ (r k).copies ≤ 2 := fun h => small (status.mpr h)
    change 3 ≤ (r k).copies
    omega

private theorem unbanded_cases (i j : Fin 7) (mem : (i,j) ∈ sevenFourLongTerminalPairs)
    (notBand : (i,j) ∉ sevenFourLongTerminalBandPairs) :
    (i,j)=(0,5) ∨ (i,j)=(1,3) ∨ (i,j)=(1,4) := by
  revert i j
  decide +kernel

private theorem excluded_at_representative
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩=oneCoefficient)
    (i j : Fin 7) (mem : (i,j) ∈ sevenFourLongTerminalPairs)
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k ∈ ([i,j,6] : List (Fin 7)) then r.copies ≤ 2 else 3 ≤ r.copies) : False := by
  by_cases band : (i,j) ∈ sevenFourLongTerminalBandPairs
  · let word := [a,b,c,d,e,f,g].map KernelRun.signedCopies
    have inTemplates := sevenSquaredCapThreeTemplate_mem a b c d e f g [i,j,6] positive bounds
    have passes (width : Nat) := sevenSquaredPackedBandPair_of_unitJones width v a b c d e f g
      ha hb hc hd he hf hg positive factor unit
    have contradiction := sevenSquaredRefinedProfile_of_checked [i,j,6] (fun _ => false)
      (sevenFourLongTerminalBandPairs_checked i j band) word inTemplates passes
    cases contradiction
  rcases unbanded_cases i j mem band with same | same | same
  · injection same with iVal jVal
    subst i
    subst j
    exact normalized_fifthPower_not_unitJones_of_seven_squared_fourLong_endpoints
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  · injection same with iVal jVal
    subst i
    subst j
    exact normalized_fifthPower_not_unitJones_of_seven_squared_fourLong_second_fourth_terminal
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  · injection same with iVal jVal
    subst i
    subst j
    exact normalized_fifthPower_not_unitJones_of_seven_squared_fourLong_second_fifth_terminal
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit

private theorem swapShortPositions (i j k : Fin 7) :
    k ∈ ([sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i,6] : List (Fin 7)) ↔
      sevenSquaredPrefixReflection k ∈ ([i,j,6] : List (Fin 7)) := by
  revert i j k
  decide +kernel

/-- A unit-Jones normalized fifth power with seven first-to-first
alternating squared runs has a long last run. -/
theorem squared_first_seven_unitJones_fourLong_terminal_long
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩=oneCoefficient) :
    3 ≤ g.copies := by
  by_cases gShort : g.copies ≤ 2
  · exfalso
    have alt : Alternating a [b,c,d,e,f,g] :=
      .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
        (.next (by simp [hd,he]) (.next (by simp [he,hf]) (.next (by simp [hf,hg]) .last)))))
    have count := seven_alternating_squared_runs_longCount_eq_four_of_unitJones
      v a b c d e f g alt positive factor unit
    obtain ⟨i,j,ordered,inPrefix,bounds⟩ := terminal_pair_of_count a b c d e f g gShort count
    rcases sevenFourLongTerminalPair_representative i j ordered inPrefix with direct | dual
    · exact excluded_at_representative v a b c d e f g ha hb hc hd he hf hg positive factor unit i j direct bounds
    · let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
      exact excluded_at_representative seed f.dual e.dual d.dual c.dual b.dual a.dual g
        (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
        (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
        (sevenSquaredPrefixReflection_positive a b c d e f g positive) rfl
        (squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit) _ _ dual
        (by
          intro k
          simp only [sevenSquaredPrefixReflection_copies,swapShortPositions]
          exact bounds (sevenSquaredPrefixReflection k))
  · omega

/-- If the alternating order starts on the first generator, the last run
is long. If it starts on the second generator, the first run is long. -/
theorem seven_alternating_squared_runs_end_long_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩=oneCoefficient) :
    if a.second then 3 ≤ a.copies else 3 ≤ g.copies := by
  have other {first second : Bool} (different : first ≠ second) : second = !first := by
    cases first <;> cases second <;> simp_all
  cases alt with
  | next ab alt =>
    cases alt with
    | next bc alt =>
      cases alt with
      | next cd alt =>
        cases alt with
        | next de alt =>
          cases alt with
          | next ef alt =>
            cases alt with
            | next fg _ =>
              have hb := other ab
              have hc : c.second=a.second := by rw [other bc,hb,Bool.not_not]
              have hd : d.second= !a.second := by rw [other cd,hc]
              have he : e.second=a.second := by rw [other de,hd,Bool.not_not]
              have hf : f.second= !a.second := by rw [other ef,he]
              have hg : g.second=a.second := by rw [other fg,hf,Bool.not_not]
              cases ha : a.second
              · exact squared_first_seven_unitJones_fourLong_terminal_long
                  v a b c d e f g ha (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd)
                  (he.trans ha) (by simpa [ha] using hf) (hg.trans ha) positive factor unit
              · let final : KernelRun := ⟨false,a.sign.flip,a.copies⟩
                let seed := squaredRunsSeed [b,c,d,e,f,g,final]
                have cycled := squared_second_seven_unitJones_cycle v a b c d e f g ha factor unit
                have cycledPositive : ∀ r ∈ [b,c,d,e,f,g,final], 0 < r.copies := by
                  intro r mem
                  change r ∈ [b,c,d,e,f,g]++[final] at mem
                  rcases List.mem_append.mp mem with tail | last
                  · exact positive r (List.mem_cons_of_mem _ tail)
                  · have eq : r=final := by simpa using last
                    rw [eq]
                    exact positive a (by simp)
                exact squared_first_seven_unitJones_fourLong_terminal_long
                  seed b c d e f g final
                  (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd)
                  (he.trans ha) (by simpa [ha] using hf) (hg.trans ha) rfl cycledPositive rfl cycled

end Jones.TL₄.FoldKernelTransfer
