import Proofs.FourStrandSquaredSevenOneUnitZero
import Proofs.FourStrandSquaredSevenOneUnitOne
import Proofs.FourStrandSquaredSevenOneUnitTwo
import Proofs.FourStrandSquaredSevenOneUnitThree
import Proofs.FourStrandSquaredSevenOneUnitFour
import Proofs.FourStrandSquaredSevenOneUnitFive
import Proofs.FourStrandSquaredSevenOneUnitOneMiddle
import Proofs.FourStrandSquaredSevenOneUnitOneWide
import Proofs.FourStrandSquaredSevenOneUnitTwoMiddle
import Proofs.FourStrandSquaredSevenOneUnitTwoWide
import Proofs.FourStrandSquaredSevenOneUnitThreeMiddle
import Proofs.FourStrandSquaredSevenOneUnitThreeWide
import Proofs.FourStrandSquaredSevenOneUnitFourMiddle
import Proofs.FourStrandSquaredSevenOneUnitFourWide

/-! Seven nonempty alternating squared runs need at least two single squares
when the normalized fifth power has unit Jones. -/

namespace Jones.TL₄.FoldKernelTransfer

private def thinTable (h : Fin 7) : Sign → List (List Int) :=
  match h.val with
  | 0 => sevenOneUnitThinZero
  | 1 => sevenOneUnitThinOne
  | 2 => sevenOneUnitThinTwo
  | 3 => sevenOneUnitThinThree
  | 4 => sevenOneUnitThinFour
  | 5 => sevenOneUnitThinFive
  | _ => fun _ => []

private def middleTable (h : Fin 7) : Sign → List (List Int) :=
  match h.val with
  | 0 => sevenOneUnitMiddleZero
  | 1 => sevenOneUnitMiddleOne
  | 2 => sevenOneUnitMiddleTwo
  | 3 => sevenOneUnitMiddleThree
  | 4 => sevenOneUnitMiddleFour
  | 5 => sevenOneUnitMiddleFive
  | _ => fun _ => []

private theorem prefix_positions (h : Fin 7) (inPrefix : h.val < 6) :
    h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega

private theorem thin_checked (h : Fin 7) (inPrefix : h.val < 6) (sign : Sign) :
    sevenOneUnitThin h sign = thinTable h sign := by
  have cases := prefix_positions h inPrefix
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sevenOneUnitThinZero_checked sign
  · exact sevenOneUnitThinOne_checked sign
  · exact sevenOneUnitThinTwo_checked sign
  · exact sevenOneUnitThinThree_checked sign
  · exact sevenOneUnitThinFour_checked sign
  · exact sevenOneUnitThinFive_checked sign

private theorem middle_checked (h : Fin 7) (inPrefix : h.val < 6) (sign : Sign) :
    sevenOneUnitMiddle (thinTable h sign) = middleTable h sign := by
  have cases := prefix_positions h inPrefix
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sevenOneUnitMiddleZero_checked sign
  · exact sevenOneUnitMiddleOne_checked sign
  · exact sevenOneUnitMiddleTwo_checked sign
  · exact sevenOneUnitMiddleThree_checked sign
  · exact sevenOneUnitMiddleFour_checked sign
  · exact sevenOneUnitMiddleFive_checked sign

private theorem wide_checked (h : Fin 7) (inPrefix : h.val < 6) (sign : Sign) :
    sevenOneUnitWideCheck (middleTable h sign) = true := by
  have cases := prefix_positions h inPrefix
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sevenOneUnitWideZero_checked sign
  · exact sevenOneUnitWideOne_checked sign
  · exact sevenOneUnitWideTwo_checked sign
  · exact sevenOneUnitWideThree_checked sign
  · exact sevenOneUnitWideFour_checked sign
  · exact sevenOneUnitWideFive_checked sign

private theorem first_to_first_at_least_two_single_squares
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    2 ≤ ([a,b,c,d,e,f,g].filter fun r => r.copies == 1).length := by
  obtain ⟨r,mem,one⟩ := squared_first_seven_unitJones_has_unit_in_prefix
    v a b c d e f g ha hb hc hd he hf hg positive factor unit
  have atLeastOne : 0 < ([a,b,c,d,e,f,g].filter fun r => r.copies == 1).length :=
    List.length_pos_iff_exists_mem.mpr
      ⟨r,List.mem_filter.mpr ⟨List.mem_append_left [g] mem,by simp [one]⟩⟩
  apply Classical.byContradiction
  intro small
  have single : ([a,b,c,d,e,f,g].filter fun r => r.copies == 1).length = 1 := by omega
  have many := seven_alternating_squared_runs_longCount_of_unitJones v a b c d e f g alt positive factor unit
  exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_oneUnit_checks
    thinTable middleTable thin_checked middle_checked wide_checked
    v a b c d e f g alt ha hb hc hd he hf hg positive single many factor unit

private theorem other_side {a b : Bool} (different : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- In either generator order, a unit-Jones normalized fifth power with
seven alternating squared runs has at least two single-square runs. -/
theorem seven_alternating_squared_runs_unitCount_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    2 ≤ ([a,b,c,d,e,f,g].filter fun r => r.copies == 1).length := by
  have originalAlt := alt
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
              · exact first_to_first_at_least_two_single_squares v a b c d e f g originalAlt
                  ha (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd) (he.trans ha)
                  (by simpa [ha] using hf) (hg.trans ha) positive factor unit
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
                have cycledAlt : Alternating b [c,d,e,f,g,final] :=
                  .next bc (.next cd (.next de (.next ef (.next fg (.next
                    (by change g.second ≠ false; simp [hg,ha]) .last)))))
                have bound := first_to_first_at_least_two_single_squares seed b c d e f g final cycledAlt
                  (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd) (he.trans ha)
                  (by simpa [ha] using hf) (hg.trans ha) rfl cycledPositive rfl cycled
                have singleton : ([final].filter fun r => r.copies == 1).length =
                    ([a].filter fun r => r.copies == 1).length := by
                  simp only [List.filter_cons, List.filter_nil]
                  split <;> simp_all [final]
                change 2 ≤ (([a]++body).filter fun r => r.copies == 1).length
                change 2 ≤ ((body++[final]).filter fun r => r.copies == 1).length at bound
                simpa only [List.filter_append,List.length_append,singleton,Nat.add_comm] using bound

end Jones.TL₄.FoldKernelTransfer
