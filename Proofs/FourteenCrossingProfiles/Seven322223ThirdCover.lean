import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck0
import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck2
import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck4
import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck8
import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck10
import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck12
import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck16
import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck20
import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck24
import Proofs.FourteenCrossingProfiles.Seven322223ThirdCheck28

/-! Complete detection for the third representative of the seven-strand profile. -/

namespace Jones.FourteenCrossing.Seven322223.Third

open AdjacentProjection

private theorem allChecked : (List.range 32).all check = true := by
  have partition : List.range 32 =
      List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 4 ++
      List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 4 ++
      List.range' 16 4 ++ List.range' 20 4 ++ List.range' 24 4 ++ List.range' 28 4 := by
    decide +kernel
  rw [partition]
  simp only [List.all_append,checked0,checked2,checked4,checked8,checked10,checked12,checked16,checked20,
    checked24,checked28,Bool.and_self]

private theorem suffixes_length : suffixes.length = 32 := by decide +kernel

/-- Every knot with unit Jones coefficients at the third order is detected
once it is in the packed cover. -/
theorem detects {hints : List LoweringHint} {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 third hints)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  obtain ⟨suffix,listed,member⟩ := mem_batch eligible unit
  obtain ⟨i,entry⟩ := List.mem_iff_getElem?.mp listed
  have within := (List.getElem?_eq_some_iff.mp entry).1
  have checked := List.all_eq_true.mp allChecked i (List.mem_range.mpr (suffixes_length ▸ within))
  exact detected i suffix entry checked w member knot unit

end Jones.FourteenCrossing.Seven322223.Third

namespace Jones.FourteenCrossing.Seven322223

open AdjacentProjection ThirteenCrossing

/-- The first two representatives suffice after detection of the third. -/
theorem reduce_to_two_representatives {r : List Nat} (listed : r ∈ ordersFor 6 [3,2,2,2,2,3])
    {hints : List LoweringHint} {w : BraidWord 6} (eligible : w ∈ signedPackedCandidates 6 r hints)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ ∃ target ∈ representatives.take 2, ∃ v ∈ signedPackedCandidates 6 target [],
      IsKnot ⟨6,v⟩ ∧ jonesCoefficient ⟨6,v⟩ = oneCoefficient ∧ MarkovEquivalent ⟨6,w⟩ ⟨6,v⟩ := by
  rcases reduce_to_representatives listed eligible knot unit with done |
    ⟨target,member,v,signed,vKnot,vUnit,move⟩
  · exact .inl done
  · change target ∈ representatives.take 2 ++ [third] at member
    rcases List.mem_append.mp member with remaining | solved
    · exact .inr ⟨target,remaining,v,signed,vKnot,vUnit,move⟩
    · obtain rfl := List.mem_singleton.mp solved
      exact .inl (move.trans (Third.detects signed vKnot vUnit))

end Jones.FourteenCrossing.Seven322223
