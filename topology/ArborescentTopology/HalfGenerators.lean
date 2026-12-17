import ArborescentTopology.AlternatingSeeds

/-!
# Halving the generator count from a spherical projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Direct Holonomy Raw.Laurent

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {n : ℕ}


theorem Crossings.alternating (D : Crossings K (n+1)) (k : IsCircle K) :
    ∃ v : Fin (n/2+1) → Fin (n+1), D.Forces v := by
  obtain ⟨C⟩ := D.circuit k (Nat.succ_pos _)
  have := isConnected_iff_connectedSpace.mp k.connected
  rw [show n/2+1 = (n+1+1)/2 by omega]
  exact ⟨C.alternate,C.forces (Nat.succ_pos _)⟩

theorem Projection.half (t : Projection K (n+1)) (h : BranchMap r τ K)
    (j : Standard τ) (k : IsCircle K) (w : W) :
    ∃ f : Fin (n/2) → FundamentalGroup W w, Subgroup.closure (Set.range f) = ⊤ := by
  obtain ⟨D⟩ := t.list
  obtain ⟨_,v⟩ := D.alternating k
  exact D.generators h j t k v w

theorem HasProjection.half (a : HasProjection K (n+1)) (h : BranchMap r τ K)
    (j : Standard τ) (k : IsCircle K) (w : W) :
    ∃ f : Fin (n/2) → FundamentalGroup W w, Subgroup.closure (Set.range f) = ⊤ := by
  obtain ⟨L,⟨H,_,e⟩,t⟩ := a
  rw [← e] at t
  exact t.half (h.transport _) j (k.image _) w

theorem HasProjection.rank (a : HasProjection K (n+1)) (h : BranchMap r τ K)
    (j : Standard τ) (k : IsCircle K) (w : W) [Group.FG (FundamentalGroup W w)] :
    2 * Group.rank (FundamentalGroup W w) ≤ n := by
  obtain ⟨f,l⟩ := a.half h j k w
  have e : {x | x ∈ List.ofFn f} = Set.range f := Set.ext fun _ => List.mem_ofFn
  have b := rank_list (List.ofFn f) (by rwa [e])
  rw [List.length_ofFn] at b
  omega

end Jones.Arborescent.Pillow.Geometry.Screen
