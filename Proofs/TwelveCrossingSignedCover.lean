import Proofs.TwelveCrossingOrderCover
import Proofs.ProjectionBraidRecipes
import Proofs.BraidRunSignCover
import Proofs.MatchingJonesEvaluation
import Proofs.FiveStrandExteriorTrace

/-! A signed five-strand cover at twelve crossings. -/

namespace Jones.TwelveCrossing

open OverlapPartition AdjacentProjection BraidRunSigns BoundaryMatchingTransfer

private def testedSignings (order : List Nat) (keep : BraidWord 4 → Bool) : List (BraidWord 4) :=
  (signings (decodeIndices 4 order)).filter fun w =>
    firstPositive w && seamSigns w && checkEnds w && keep w &&
      Strands5.Exterior.determinantTest w && unitAtTwo Strands5.model w

private def keepComputedRecipes (order : List Nat) : BraidWord 4 → Bool :=
  let recipes := loweringRecipes (decodeIndices 4 order)
  fun w => noApplicableRecipe w recipes

/-- Signings of one minimal order after the sign and trace filters. -/
def candidatesFor (order : List Nat) : List (BraidWord 4) :=
  testedSignings order (keepComputedRecipes order)

def candidates : List (BraidWord 4) := unsignedOrders.flatMap candidatesFor

/-- Filter signings using supplied downward moves whose targets can be checked directly. -/
def candidatesWithHints (order : List Nat) (hints : List LoweringHint) : List (BraidWord 4) :=
  testedSignings order (fun w => noApplicableHints w hints)

private theorem shortened
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    {w v : BraidWord 4} (length : w.length = 12) (knot : IsKnot ⟨4,w⟩)
    (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient)
    (move : MarkovEquivalent ⟨4,w⟩ ⟨4,v⟩) (small : v.length+2 = w.length) :
    IsUnknot ⟨4,w⟩ :=
  move.trans (detectEleven ⟨4,v⟩ (by change v.length ≤ 11; omega)
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

private theorem detect_or_list (keep : List Nat → BraidWord 4 → Bool)
    (keepLeast : ∀ (w : BraidWord 4), unsigned w ∈ unsignedOrders → IsLeastNormal w →
      keep (unsigned w) w = true)
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (w : BraidWord 4) (length : w.length = 12) (order : unsigned w ∈ unsignedOrders)
    (least : IsLeastNormal w) (positive : firstPositive w = true) (ends : ShortBoundarySigns ⟨4,w⟩)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    IsUnknot ⟨4,w⟩ ∨ w ∈ unsignedOrders.flatMap (fun r => testedSignings r (keep r)) := by
  rcases signed_or_cancel w with signed | ⟨v,small,move⟩
  · rcases seam_or_cancel w with seam | ⟨v,small,move⟩
    · have endsPass := checkEnds_of_constraints w ends
      have recipesPass := keepLeast w order least
      have tracePass := unitAtTwo_of_unit Strands5.model Strands5.vertical Strands5.closes_le
        Strands5.loops_le_one w unit
      have detPass := Strands5.Exterior.determinantTest_of_unitAtTwo w tracePass
      refine .inr (List.mem_flatMap.mpr ⟨_,order,?_⟩)
      simp [testedSignings,decode_unsigned,List.mem_filter,signed,positive,seam,endsPass,
        recipesPass,detPass,tracePass]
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
private theorem reduce_twelve_with_filter (keep : List Nat → BraidWord 4 → Bool)
    (keepLeast : ∀ (w : BraidWord 4), unsigned w ∈ unsignedOrders → IsLeastNormal w →
      keep (unsigned w) w = true)
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ w ∈ unsignedOrders.flatMap (fun r => testedSignings r (keep r)), IsKnot ⟨4,w⟩ ∧
      jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨4,w⟩) := by
  rcases reduce_twelve_to_orders detectEleven b length knot unit with done |
    ⟨w,size,order,least,wKnot,ends,wUnit,equiv⟩
  · exact .inl done
  by_cases positive : firstPositive w = true
  · rcases detect_or_list keep keepLeast detectEleven w size order least positive ends wKnot wUnit with done | listed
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
  rcases detect_or_list keep keepLeast detectEleven c.mirror.word mirrorSize mirrorOrder (least_mirror w least)
    mirrorPositive (boundary_mirror c ends) mirrorKnot mirrorUnit with done | listed
  · exact .inl (mirrorEquiv.mpr done)
  · exact .inr ⟨_,listed,mirrorKnot,mirrorUnit,mirrorEquiv⟩

/-- Every remaining twelve-crossing case reaches a word in the signed cover. -/
theorem reduce_twelve_to_candidates
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ w ∈ candidates, IsKnot ⟨4,w⟩ ∧
      jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨4,w⟩) := by
  apply reduce_twelve_with_filter keepComputedRecipes _ detectEleven b length knot unit
  intro w _ least
  simpa only [keepComputedRecipes,decode_unsigned] using noApplicableRecipe_of_least w least

/-- Checked, incomplete lists of lowering hints may be used in the signed
cover. A missing hint can only leave extra signings to check. -/
theorem reduce_twelve_using_hints (hints : List Nat → List LoweringHint)
    (checked : ∀ r ∈ unsignedOrders, (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true)
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ r ∈ unsignedOrders, ∃ w ∈ candidatesWithHints r (hints r),
      IsKnot ⟨4,w⟩ ∧ jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨4,w⟩) := by
  have keepLeast (w : BraidWord 4) (member : unsigned w ∈ unsignedOrders) (least : IsLeastNormal w) :
      noApplicableHints w (hints (unsigned w)) = true := by
    refine noApplicableHints_of_least w least _ ?_
    simpa only [decode_unsigned] using checked (unsigned w) member
  rcases reduce_twelve_with_filter (fun r w => noApplicableHints w (hints r)) keepLeast
    detectEleven b length knot unit with done | ⟨w,member,wKnot,wUnit,equiv⟩
  · exact .inl done
  · obtain ⟨r,root,listed⟩ := List.mem_flatMap.mp member
    exact .inr ⟨r,root,w,listed,wKnot,wUnit,equiv⟩

/-- Certificates for individual unsigned orders suffice to close the
twelve-crossing cover. Each certificate supplies its own lowering hints. -/
theorem detect_twelve_of_order_certificates
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (certify : ∀ r ∈ unsignedOrders, ∃ hints : List LoweringHint,
      hints.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
      ∀ w ∈ candidatesWithHints r hints, IsKnot ⟨4,w⟩ →
        jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  classical
  let hints (r : List Nat) := if member : r ∈ unsignedOrders then
    (certify r member).choose else []
  have localCertificate (r : List Nat) (member : r ∈ unsignedOrders) :
      (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true ∧
      ∀ w ∈ candidatesWithHints r (hints r), IsKnot ⟨4,w⟩ →
        jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ := by
    simpa only [hints, dite_eq_left member] using (certify r member).choose_spec
  rcases reduce_twelve_using_hints hints (fun r member => (localCertificate r member).1)
    detectEleven b length knot unit with done | ⟨r,member,w,listed,wKnot,wUnit,equiv⟩
  · exact done
  · exact equiv.mpr ((localCertificate r member).2 w listed wKnot wUnit)

end Jones.TwelveCrossing
