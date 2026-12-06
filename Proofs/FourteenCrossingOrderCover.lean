import Proofs.FourteenCrossingReduction

/-! Unsigned orders for the five- and seven-strand fourteen-crossing cores. -/

namespace Jones.FourteenCrossing

open AdjacentProjection OverlapPartition SingletonCut

/-- An unresolved case is covered by the finite unsigned enumeration or
separates into two repeated seven-crossing four-strand factors. -/
theorem reduce_to_unsigned_orders_or_middle_split
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨
      (∃ a : Braid, a.word.length = 14 ∧ (a.gaps = 4 ∨ a.gaps = 6) ∧
        unsigned a.word ∈ ThirteenCrossing.unsignedOrders a.gaps (14 - 2*a.gaps) ∧
        IsLeastNormal a.word ∧ ShortBoundarySigns a ∧ IsKnot a ∧
        jonesCoefficient a = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot a)) ∨
      (∃ low high : BraidWord 3, low.length = 7 ∧ high.length = 7 ∧
        IsKnot ⟨3,low⟩ ∧ IsKnot ⟨3,high⟩ ∧
        jonesCoefficient ⟨3,low⟩ = oneCoefficient ∧ jonesCoefficient ⟨3,high⟩ = oneCoefficient ∧
        (∀ i, 2 ≤ (low.map Crossing.index).count i) ∧ (∀ i, 2 ≤ (high.map Crossing.index).count i) ∧
        (IsUnknot b ↔ IsUnknot (overlap low high))) := by
  rcases reduce_to_normal_core b length knot unit with done |
    ⟨⟨n,w⟩,size,width,normal,least,symmetry,reversal,wKnot,wUnit,equiv,ends,middle,extra,count,each⟩
  · exact .inl done
  by_cases separated : ∃ split : Nat, 0 < split ∧ split < n ∧ SeparatedAt split w
  · obtain ⟨cut,positive,inside,split⟩ := separated
    rcases middle cut ⟨positive,inside⟩ split with ⟨rfl,rfl⟩
    have repeated (i : Fin 6) : 2 ≤ (w.map Crossing.index).count i := by
      rw [each]
      omega
    obtain ⟨low, high, move, ll, hl, lk, hk, lu, hu, lr, hr⟩ :=
      middle_split_factors w (Nat.le_of_eq size) wKnot wUnit repeated split
    have same : IsUnknot ⟨6,w⟩ ↔ IsUnknot (overlap low high) :=
      ⟨move.symm.trans, move.trans⟩
    exact .inr (.inr ⟨low,high,ll,hl,lk,hk,lu,hu,lr,hr,equiv.trans same⟩)
  · have joined (cut : Nat) (inside : 0 < cut ∧ cut < n) : ¬ SeparatedAt cut w :=
      fun split => separated ⟨cut,inside.1,inside.2,split⟩
    have included := ThirteenCrossing.member_unsignedOrders w extra count each normal wKnot
      symmetry reversal joined
    exact .inr (.inl ⟨⟨n,w⟩,size,width,included,least,ends,wKnot,wUnit,equiv⟩)

end Jones.FourteenCrossing
