import Proofs.FourStrandOverlapShortening
import Proofs.FourteenCrossingReduction

/-! Unsigned orders for the five- and seven-strand fourteen-crossing cores. -/

namespace Jones.FourteenCrossing

open AdjacentProjection OverlapPartition SingletonCut

/-- Every unresolved case is covered by the finite unsigned enumeration
on five or seven strands. -/
theorem reduce_to_unsigned_orders_with_minimum
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨
      ∃ a : Braid, a.word.length = 14 ∧ (a.gaps = 4 ∨ a.gaps = 6) ∧
        unsigned a.word ∈ ThirteenCrossing.unsignedOrders a.gaps (14 - 2*a.gaps) ∧
        IsLeastNormal a.word ∧ IsLeastDetectionOrder a.word ∧ ShortBoundarySigns a ∧ IsKnot a ∧
        jonesCoefficient a = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot a) := by
  rcases reduce_to_normal_core_with_minimum b length knot unit with done |
    ⟨⟨n,w⟩,size,width,normal,least,minimum,symmetry,reversal,wKnot,wUnit,equiv,ends,middle,extra,count,each⟩
  · exact .inl done
  by_cases separated : ∃ split : Nat, 0 < split ∧ split < n ∧ SeparatedAt split w
  · obtain ⟨cut,positive,inside,split⟩ := separated
    rcases middle cut ⟨positive,inside⟩ split with ⟨rfl,rfl⟩
    have repeated (i : Fin 6) : 2 ≤ (w.map Crossing.index).count i := by
      rw [each]
      omega
    obtain ⟨low, high, factor, lowLen, highLen, lowKnot, _, lowUnit, _, lowRepeated, _⟩ :=
      middle_split_factors w (Nat.le_of_eq size) wKnot wUnit repeated split
    obtain ⟨short, replay, less⟩ :=
      FourStrandOverlapShortening.shorten_overlap low high lowLen lowKnot lowUnit lowRepeated
    have move := factor.trans replay
    have shortLen : short.word.length < 14 := by
      simpa [overlap,lowLen,highLen] using less
    exact .inl (equiv.mpr (move.trans
      (ThirteenCrossing.detects_for_word_length_le_thirteen short (by omega)
        (isKnot_of_markov move wKnot) ((jonesCoefficient_markov move).symm.trans wUnit))))
  · have joined (cut : Nat) (inside : 0 < cut ∧ cut < n) : ¬ SeparatedAt cut w :=
      fun split => separated ⟨cut,inside.1,inside.2,split⟩
    have included := ThirteenCrossing.member_unsignedOrders w extra count each normal wKnot
      symmetry reversal joined
    exact .inr ⟨⟨n,w⟩,size,width,included,least,minimum,ends,wKnot,wUnit,equiv⟩

theorem reduce_to_unsigned_orders
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨
      ∃ a : Braid, a.word.length = 14 ∧ (a.gaps = 4 ∨ a.gaps = 6) ∧
        unsigned a.word ∈ ThirteenCrossing.unsignedOrders a.gaps (14 - 2*a.gaps) ∧
        IsLeastNormal a.word ∧ ShortBoundarySigns a ∧ IsKnot a ∧
        jonesCoefficient a = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot a) := by
  rcases reduce_to_unsigned_orders_with_minimum b length knot unit with done |
    ⟨a,size,width,orders,least,_,ends,aKnot,aUnit,equiv⟩
  · exact .inl done
  · exact .inr ⟨a,size,width,orders,least,ends,aKnot,aUnit,equiv⟩

end Jones.FourteenCrossing
