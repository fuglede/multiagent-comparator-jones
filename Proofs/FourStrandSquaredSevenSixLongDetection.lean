import Proofs.FourStrandSquaredSevenThreeLongComplete
import Proofs.FourStrandSquaredSevenSixLongZero
import Proofs.FourStrandSquaredSevenSixLongOne
import Proofs.FourStrandSquaredSevenSixLongTwo
import Proofs.FourStrandSquaredSevenSixLongThree
import Proofs.FourStrandSquaredSevenSixLongFour
import Proofs.FourStrandSquaredSevenSixLongFive

/-! The seven-run case with at least six longer squared runs. -/

namespace Jones.TL₄.FoldKernelTransfer

private theorem sevenSixLongBandBatch_checked (h : Fin 7) (inPrefix : h.val < 6) (sign : Sign) :
    sevenSixLongBandBatch h sign = true := by
  have values : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sevenSixLongBandBatch_zero sign
  · exact sevenSixLongBandBatch_one sign
  · exact sevenSixLongBandBatch_two sign
  · exact sevenSixLongBandBatch_three sign
  · exact sevenSixLongBandBatch_four sign
  · exact sevenSixLongBandBatch_five sign

private theorem other_side {a b : Bool} (different : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- At least six runs of more than two squares exclude unit Jones in
either generator order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_least_six_long
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (many : 6 ≤ ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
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
              have hb : b.second = !a.second := other_side ab
              have hc : c.second = a.second := by rw [other_side bc,hb,Bool.not_not]
              have hd : d.second = !a.second := by rw [other_side cd,hc]
              have he : e.second = a.second := by rw [other_side de,hd,Bool.not_not]
              have hf : f.second = !a.second := by rw [other_side ef,he]
              have hg : g.second = a.second := by rw [other_side fg,hf,Bool.not_not]
              cases ha : a.second
              · exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_at_least_six_long_of_batches
                  sevenSixLongBandBatch_checked v a b c d e f g ha (by simpa [ha] using hb) (hc.trans ha)
                  (by simpa [ha] using hd) (he.trans ha) (by simpa [ha] using hf) (hg.trans ha) positive many factor unit
              · let final : KernelRun := ⟨false,a.sign.flip,a.copies⟩
                let body := [b,c,d,e,f,g]
                let seed := squaredRunsSeed (body++[final])
                have cycled := squared_second_seven_unitJones_cycle v a b c d e f g ha factor unit
                have cycledPositive : ∀ r ∈ body++[final], 0 < r.copies := by
                  intro r mem
                  rcases List.mem_append.mp mem with tail | last
                  · exact positive r (List.mem_cons_of_mem _ tail)
                  · have eq : r=final := by simpa using last
                    rw [eq]
                    exact positive a (by simp)
                have singleton : ([final].filter fun r => 2 < r.copies).length =
                    ([a].filter fun r => 2 < r.copies).length := by
                  by_cases long : 2<a.copies <;> simp [final,long]
                have cycledMany : 6 ≤ ((body++[final]).filter fun r => 2 < r.copies).length := by
                  change 6 ≤ (([a]++body).filter fun r => 2 < r.copies).length at many
                  simp only [List.filter_append,List.length_append] at many ⊢
                  omega
                exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_at_least_six_long_of_batches
                  sevenSixLongBandBatch_checked seed b c d e f g final
                  (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd) (he.trans ha)
                  (by simpa [ha] using hf) (hg.trans ha) rfl cycledPositive cycledMany rfl cycled

/-- Any unit-Jones normalized fifth power in the seven-run family has
exactly four or five squared runs of length greater than two. -/
theorem seven_alternating_squared_runs_longCount_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let count := ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length
    count = 4 ∨ count = 5 := by
  let count := ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length
  have lower : 4 ≤ count := by
    apply Classical.byContradiction
    intro small
    exact normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_most_three_long
      v a b c d e f g alt positive (by omega) factor unit
  have upper : count ≤ 5 := by
    apply Classical.byContradiction
    intro large
    exact normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_least_six_long
      v a b c d e f g alt positive (by omega) factor unit
  omega

end Jones.TL₄.FoldKernelTransfer
