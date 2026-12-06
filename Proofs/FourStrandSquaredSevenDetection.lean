import Proofs.FourStrandSquaredSevenShortRuns
import Proofs.FourStrandSquaredSevenTwoLong
import Proofs.FourStrandSquaredSixRunCertificate

/-! Detection through seven alternating squared runs with a condition on
runs of length seven. -/

namespace Jones.TL₄.FoldKernelTransfer

private theorem other_side {a b : Bool} (different : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem first_to_first_seven_not_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (limit : Nat) (bounded : limit ≤ 2) (verified : limit=2 → sevenTwoLongCertificate=true)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ limit)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  by_cases short : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ 1
  · exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_at_most_one_long v a b c d e f g
      ha hb hc hd he hf hg positive short factor
  · exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_two_long_certificate
      (verified (by omega)) v a b c d e f g ha hb hc hd he hf hg positive (by omega) factor

private theorem second_to_second_seven_not_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = true) (hb : b.second = false) (hc : c.second = true)
    (hd : d.second = false) (he : e.second = true) (hf : f.second = false) (hg : g.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (limit : Nat) (bounded : limit ≤ 2) (verified : limit=2 → sevenTwoLongCertificate=true)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ limit)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let final : KernelRun := ⟨false,a.sign.flip,a.copies⟩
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
  have oneRun : ([final].filter fun r => 2 < r.copies).length = ([a].filter fun r => 2 < r.copies).length := by
    by_cases long : 2<a.copies <;> simp [final,long]
  have cycledCount : ((body++[final]).filter fun r => 2 < r.copies).length ≤ limit := by
    change (([a]++body).filter fun r => 2 < r.copies).length ≤ limit at count
    simp only [List.filter_append,List.length_append] at count ⊢
    omega
  exact first_to_first_seven_not_unitJones seed b c d e f g final
    hb hc hd he hf hg rfl cycledPositive limit bounded verified cycledCount rfl cycled

private theorem alternating_seven_not_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (limit : Nat) (bounded : limit ≤ 2) (verified : limit=2 → sevenTwoLongCertificate=true)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ limit)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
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
              · exact first_to_first_seven_not_unitJones v a b c d e f g
                  ha (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd) (he.trans ha)
                  (by simpa [ha] using hf) (hg.trans ha) positive limit bounded verified count factor
              · exact second_to_second_seven_not_unitJones v a b c d e f g
                  ha (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd) (he.trans ha)
                  (by simpa [ha] using hf) (hg.trans ha) positive limit bounded verified count factor

/-- Seven alternating squared runs with at most one run of more than
two squares are incompatible with unit Jones in either generator order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_most_one_long
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ 1)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  alternating_seven_not_unitJones v a b c d e f g alt positive 1 (by decide) (fun h => by contradiction) count factor

/-- The two-long-run certificate gives the obstruction in either
alternating generator order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_two_long_certificate
    (verified : sevenTwoLongCertificate=true)
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  alternating_seven_not_unitJones v a b c d e f g alt positive 2 (by decide) (fun _ => verified) count factor

/-- Jones detection holds through six alternating squared runs, and for
seven if at most one run has more than two squares. -/
theorem normalized_fifthPower_isUnknot_of_squared_at_most_seven_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (length : (first::rest).length ≤ 7) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (short : (first::rest).length=7 → ((first::rest).filter fun r => 2 < r.copies).length ≤ 1)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  by_cases earlier : (first::rest).length ≤ 6
  · exact normalized_fifthPower_isUnknot_of_squared_at_most_six_runs v first rest alt earlier positive factor unit
  have exactLength : rest.length = 6 := by simp at length earlier; omega
  obtain _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, tail⟩⟩⟩⟩⟩⟩ := rest
  all_goals simp at exactLength
  subst tail
  exact False.elim (normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_most_one_long
    v first b c d e f g alt positive (short rfl) factor unit)

/-- The seven-run detection theorem transfers to the negative reference. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_squared_at_most_seven_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (length : (first::rest).length ≤ 7) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (short : (first::rest).length=7 → ((first::rest).filter fun r => 2 < r.copies).length ≤ 1)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro _ mirroredUnit
  exact normalized_fifthPower_isUnknot_of_squared_at_most_seven_runs (v.map Crossing.mirror)
    first rest alt length positive short factor mirroredUnit

end Jones.TL₄.FoldKernelTransfer
