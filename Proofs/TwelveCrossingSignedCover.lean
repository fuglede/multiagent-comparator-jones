import Proofs.TwelveCrossingOrderCover
import Proofs.ProjectionBraidRecipes
import Proofs.BraidRunSignCover
import Proofs.MatchingJonesEvaluation
import Proofs.MatchingTable5

/-! A signed five-strand cover at twelve crossings. -/

namespace Jones.TwelveCrossing

open OverlapPartition AdjacentProjection BraidRunSigns BoundaryMatchingTransfer

/-- Signings of one minimal order after the sign and trace filters. -/
def candidatesFor (order : List Nat) : List (BraidWord 4) :=
  let indices := decodeIndices 4 order
  let recipes := loweringRecipes indices
  (signings indices).filter fun w =>
    firstPositive w && seamSigns w && checkEnds w &&
      noApplicableRecipe w recipes && unitAtTwo Strands5.model w

def candidates : List (BraidWord 4) := unsignedOrders.flatMap candidatesFor

private theorem shortened
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    {w v : BraidWord 4} (length : w.length = 12) (knot : IsKnot ⟨4,w⟩)
    (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient)
    (move : MarkovEquivalent ⟨4,w⟩ ⟨4,v⟩) (small : v.length+2 = w.length) :
    IsUnknot ⟨4,w⟩ :=
  move.trans (detectEleven ⟨4,v⟩ (by change v.length ≤ 11; omega)
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

private theorem detect_or_list
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (w : BraidWord 4) (length : w.length = 12) (order : unsigned w ∈ unsignedOrders)
    (least : IsLeastNormal w) (positive : firstPositive w = true) (ends : ShortBoundarySigns ⟨4,w⟩)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    IsUnknot ⟨4,w⟩ ∨ w ∈ candidates := by
  rcases signed_or_cancel w with signed | ⟨v,small,move⟩
  · rcases seam_or_cancel w with seam | ⟨v,small,move⟩
    · have endsPass := checkEnds_of_constraints w ends
      have recipesPass := noApplicableRecipe_of_least w least
      have tracePass := unitAtTwo_of_unit Strands5.model Strands5.vertical Strands5.closes_le
        Strands5.loops_le_one w unit
      refine .inr (List.mem_flatMap.mpr ⟨_,order,?_⟩)
      simp [candidatesFor,decode_unsigned,List.mem_filter,signed,positive,seam,endsPass,recipesPass,tracePass]
    · exact .inl (shortened detectEleven length knot unit move small)
  · exact .inl (shortened detectEleven length knot unit move.markov small)

private theorem least_mirror (w : BraidWord 4) (least : IsLeastNormal w) :
    IsLeastNormal (⟨4,w⟩ : Braid).mirror.word := by
  intro v move length normal
  let b : Braid := ⟨4,w⟩
  let c : Braid := ⟨4,v⟩
  change MarkovEquivalent b.mirror c at move
  have reflected : MarkovEquivalent b c.mirror := by
    simpa only [Braid.mirror_mirror] using move.mirror
  have size : c.mirror.word.length = w.length := by
    change (v.map Crossing.mirror).length = w.length
    change v.length = (w.map Crossing.mirror).length at length
    rw [List.length_map] at length ⊢
    exact length
  have form : IsNormal c.mirror.word := by
    change normalOrder 4 (unsigned c.mirror.word) = unsigned c.mirror.word
    rw [unsigned_mirror]
    exact normal
  have bound := least c.mirror.word reflected size form
  change orderCode 4 (unsigned b.word) ≤ orderCode 4 (unsigned c.mirror.word) at bound
  change orderCode 4 (unsigned b.mirror.word) ≤ orderCode 4 (unsigned c.word)
  rwa [unsigned_mirror,← unsigned_mirror c]

/-- Every remaining twelve-crossing case is equivalent for unknot detection
to a word in the filtered signed cover. -/
theorem reduce_twelve_to_candidates
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ w ∈ candidates, IsKnot ⟨4,w⟩ ∧
      jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨4,w⟩) := by
  rcases reduce_twelve_to_orders detectEleven b length knot unit with done |
    ⟨w,size,order,least,wKnot,ends,wUnit,equiv⟩
  · exact .inl done
  by_cases positive : firstPositive w = true
  · rcases detect_or_list detectEleven w size order least positive ends wKnot wUnit with done | listed
    · exact .inl (equiv.mpr done)
    · exact .inr ⟨w,listed,wKnot,wUnit,equiv⟩
  let c : Braid := ⟨4,w⟩
  have mirrorPositive : firstPositive c.mirror.word = true := by
    cases w with
    | nil => simp [firstPositive] at positive
    | cons h tail =>
      cases hs : h.sign <;> simp_all [c,firstPositive,Braid.mirror,Crossing.mirror,Sign.flip]
  have mirrorOrder : unsigned c.mirror.word ∈ unsignedOrders := by
    change unsigned c.mirror.word ∈ unsignedOrders
    rw [unsigned_mirror]
    exact order
  have mirrorSize : c.mirror.word.length = 12 := by simpa [c,Braid.mirror] using size
  have mirrorKnot : IsKnot c.mirror := by
    rw [CoxeterBraid.isKnot_iff_closureCount,Braid.indices_mirror]
    exact (CoxeterBraid.isKnot_iff_closureCount c).mp wKnot
  have mirrorUnit : jonesCoefficient c.mirror = oneCoefficient := by
    funext e
    rw [show jonesCoefficient c.mirror e = jonesCoefficient c (-e) from
      ThreeStrand.jonesCoefficient_mirror w e]
    simp [c,wUnit,oneCoefficient]
  have mirrorEquiv := equiv.trans (isUnknot_mirror_iff c).symm
  rcases detect_or_list detectEleven c.mirror.word mirrorSize mirrorOrder (least_mirror w least)
    mirrorPositive (boundary_mirror c ends) mirrorKnot mirrorUnit with done | listed
  · exact .inl (mirrorEquiv.mpr done)
  · exact .inr ⟨_,listed,mirrorKnot,mirrorUnit,mirrorEquiv⟩

end Jones.TwelveCrossing
