import Proofs.ThirteenCrossingReduction
import Proofs.TwelveCrossingDetection

/-! A finite unsigned cover for the normal thirteen-crossing cores. -/

namespace Jones.ThirteenCrossing

open AdjacentProjection OverlapPartition

private def countAt (p : List Nat) (i : Nat) : Nat := p[i]?.getD 0

/-- Assemble the adjacent projections compatible with a multiplicity profile. -/
def ordersFor (n : Nat) (p : List Nat) : List (List Nat) :=
  (assembleWords (countAt p) (fun k => TwelveCrossing.unseparatedTraceOrders
    (countAt p (k-1)) (countAt p k)) n).filter fun r =>
      ClosurePermutation.cycleCount (decodeIndices n r) == 1 &&
        symmetryMinimum n r && reversalMinimum n r

/-- Unsigned normal orders with at least two crossings for each generator. -/
def unsignedOrders (n excess : Nat) : List (List Nat) :=
  (TwelveCrossing.multiplicityProfiles n excess).flatMap (ordersFor n)

theorem member_unsignedOrders (w : BraidWord n) (extra : List (Fin n)) (size : extra.length = excess)
    (counts : ∀ i, (w.map Crossing.index).count i = 2 + extra.count i)
    (normal : IsNormal w) (knot : IsKnot ⟨n,w⟩)
    (symmetry : symmetryMinimum n (unsigned w) = true)
    (reversal : reversalMinimum n (unsigned w) = true)
    (unseparated : ∀ cut, 0 < cut ∧ cut < n → ¬ SeparatedAt cut w) :
    unsigned w ∈ unsignedOrders n excess := by
  let p := TwelveCrossing.profileFor extra
  have count (i : Nat) (valid : i < n) :
      (unsigned w).count i = countAt p i :=
    (count_unsigned w ⟨i,valid⟩).trans
      ((counts ⟨i,valid⟩).trans (TwelveCrossing.profileFor_get extra ⟨i,valid⟩).symm)
  have projection (k : Nat) (positive : 0 < k) (inside : k < n) :
      unsignedAdjacentTrace k (unsigned w) ∈
        TwelveCrossing.unseparatedTraceOrders (countAt p (k-1)) (countAt p k) :=
    TwelveCrossing.unseparatedTraceOrders_member w k ⟨positive,inside⟩ _ _
      ((count_unsigned w ⟨k-1,by omega⟩).symm.trans (count (k-1) (by omega)))
      ((count_unsigned w ⟨k,inside⟩).symm.trans (count k inside))
      (unseparated k ⟨positive,inside⟩)
  have assembled := normalOrder_mem_assemble n (unsigned w) (countAt p) _ count projection
  change normalOrder n (unsigned w) = unsigned w at normal
  rw [normal] at assembled
  have connected : ClosurePermutation.cycleCount (decodeIndices n (unsigned w)) = 1 := by
    rw [TwelveCrossing.decode_unsigned, ← ClosurePermutation.componentCount_eq_cycleCount]
    exact knot
  exact List.mem_flatMap.mpr ⟨p, TwelveCrossing.mem_multiplicityProfiles extra size,
    List.mem_filter.mpr ⟨assembled, by simp only [connected, beq_self_eq_true, symmetry, reversal, Bool.and_self]⟩⟩

/-- Replace a thirteen-crossing candidate by a word in the finite unsigned
cover, preserving the conditions for the remaining signed check. -/
theorem reduce_thirteen_to_unsigned_orders
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ a : Braid, (a.gaps = 3 ∨ a.gaps = 5) ∧ a.word.length = 13 ∧
      unsigned a.word ∈ unsignedOrders a.gaps (13-2*a.gaps) ∧ IsLeastNormal a.word ∧
      IsKnot a ∧ jonesCoefficient a = oneCoefficient ∧ ShortBoundarySigns a ∧
      (IsUnknot b ↔ IsUnknot a) := by
  rcases reduce_thirteen_to_normal_core TwelveCrossing.detects_for_word_length_le_twelve
      b length knot unit with done |
    ⟨a,exactSize,width,normal,least,symmetry,reversal,aKnot,aUnit,equiv,ends,joined,extra,size,counts⟩
  · exact .inl done
  · exact .inr ⟨a,width,exactSize,
      member_unsignedOrders a.word extra size counts normal aKnot symmetry reversal joined,
      least,aKnot,aUnit,ends,equiv⟩

end Jones.ThirteenCrossing
