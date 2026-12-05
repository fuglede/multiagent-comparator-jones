import Proofs.DoubledOverlapObstruction
import Proofs.SevenStrandOrder

/-! The doubled seven-strand case reduces to an ascending order and six signs. -/

namespace Jones.DoubledTwoPass

open OverlapPartition

/-- The two boundary pairs have opposite signs. The middle two signs
are independent in each pass. -/
def sevenStrandProfile (left right middleLeft middleRight : Sign) (i : Fin 6) : Sign :=
  if i = 0 then left else if i = 1 then left.flip else if i = 2 then middleLeft else
    if i = 3 then middleRight else if i = 4 then right.flip else right

private theorem index_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 :=
  (show ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by decide) i

private theorem pass_sign_profile (sign : Fin 6 → Sign) (left right : Sign)
    (first : sign 0 = left) (second : sign 1 = left.flip)
    (fifth : sign 4 = right.flip) (sixth : sign 5 = right) :
    sign = sevenStrandProfile left right (sign 2) (sign 3) := by
  funext i
  rcases index_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact first
  · exact second
  · rfl
  · rfl
  · exact fifth
  · exact sixth

/-- A doubled seven-strand unit-Jones knot either loses one crossing and
one gap or has a two-pass representative with the boundary signs fixed.
The ascending representative is specified by six sign choices. -/
theorem seven_strand_reduction_ascending (w : BraidWord 6) (knot : IsKnot ⟨6,w⟩)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 6, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small) ∨
    ∃ left right firstLeft firstRight secondLeft secondRight : Sign,
      MarkovEquivalent ⟨6,w⟩
        ⟨6,signedPass (List.finRange 6) (sevenStrandProfile left right firstLeft firstRight) ++
          signedPass (List.finRange 6) (sevenStrandProfile left right secondLeft secondRight)⟩ := by
  rcases seven_strand_reduction w knot unit double with collapse | ⟨alternates,left,right,at0,at1,at4,at5⟩
  · exact .inl collapse
  obtain ⟨order,earlier,later,cover,sameCrossings,group⟩ := signed_two_pass_normal_form w double alternates
  obtain ⟨first,second,sortedCrossings,normalize⟩ := ascending_two_pass order earlier later cover
  have perm := sortedCrossings.trans sameCrossings
  have firstIn (i : Fin 6) : ⟨i,first i⟩ ∈ w :=
    perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)))
  have secondIn (i : Fin 6) : ⟨i,second i⟩ ∈ w :=
    perm.mem_iff.mp (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
  have firstProfile := pass_sign_profile first left right
    (at0 _ (firstIn 0) rfl) (at1 _ (firstIn 1) rfl) (at4 _ (firstIn 4) rfl) (at5 _ (firstIn 5) rfl)
  have secondProfile := pass_sign_profile second left right
    (at0 _ (secondIn 0) rfl) (at1 _ (secondIn 1) rfl) (at4 _ (secondIn 4) rfl) (at5 _ (secondIn 5) rfl)
  refine .inr ⟨left,right,first 2,first 3,second 2,second 3,?_⟩
  rw [← firstProfile,← secondProfile]
  exact group.markov.trans normalize

end Jones.DoubledTwoPass
