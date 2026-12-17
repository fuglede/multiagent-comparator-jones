import ArborescentTopology.Overpasses

/-!
# Unrestricted spherical crossing bounds from the branched double
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Direct Holonomy Raw.Laurent

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {n : ℕ}

theorem Projection.graphs (t : Projection K n) (k : IsCircle K) (z : 0 < n) :
    ∃ P : HeightPair K, Nonempty (P.caps.Upper n) := by
  obtain ⟨_,⟨U⟩⟩ := t.passes k z
  exact U.graphs t k.connected

/-- No Conway presentation is assumed for the projection or the knot.
Every positive crossing count bounds the rank of the branched double. -/
theorem HasProjection.generators (a : HasProjection K (n+1)) (h : BranchMap r τ K)
    (j : Standard τ) (k : IsCircle K) (x : W) :
    ∃ f : Fin n → FundamentalGroup W x, Subgroup.closure (Set.range f) = ⊤ := by
  obtain ⟨L,⟨H,_,e⟩,t⟩ := a
  rw [← e] at t
  obtain ⟨_,⟨U⟩⟩ := t.graphs (k.image _) (Nat.succ_pos _)
  exact U.generators (h.transport _) j x

theorem HasProjection.representations (a : HasProjection K (n+1)) (h : BranchMap r τ K)
    (j : Standard τ) (k : IsCircle K) (x : W) (G : Type) [Group G] [Finite G] :
    Nat.card (FundamentalGroup W x →* G) ≤ Nat.card G ^ n := by
  obtain ⟨f,t⟩ := a.generators h j k x
  let d (m : FundamentalGroup W x →* G) : Fin n → G := m ∘ f
  have v : Function.Injective d := by
    intro m l w
    apply MonoidHom.eq_of_eqOn_dense t
    rintro _ ⟨i,rfl⟩
    exact congrFun w i
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective d v

theorem HasProjection.one (a : HasProjection K 1) (h : BranchMap r τ K)
    (j : Standard τ) (k : IsCircle K) : SimplyConnectedSpace W := by
  obtain ⟨L,⟨H,_,e⟩,t⟩ := a
  rw [← e] at t
  obtain ⟨_,⟨U⟩⟩ := t.graphs (k.image _) zero_lt_one
  exact U.one (h.transport _) j

theorem HasProjection.two (a : HasProjection K 2) (h : BranchMap r τ K)
    (j : Standard τ) (k : IsCircle K) (x : W) : IsCyclic (FundamentalGroup W x) := by
  obtain ⟨L,⟨H,_,e⟩,t⟩ := a
  rw [← e] at t
  obtain ⟨_,⟨U⟩⟩ := t.graphs (k.image _) (by decide)
  exact U.two (h.transport _) j x

theorem HasProjection.perfect (a : HasProjection K 2) (h : BranchMap r τ K)
    (j : Standard τ) (k : IsCircle K) (x : W)
    (v : Subsingleton (Group.Abelianization (FundamentalGroup W x))) : SimplyConnectedSpace W := by
  obtain ⟨L,⟨H,_,e⟩,t⟩ := a
  rw [← e] at t
  obtain ⟨_,⟨U⟩⟩ := t.graphs (k.image _) (by decide)
  exact U.perfect (h.transport _) j x v

theorem crossings_two (P : Presentation K) (i : IsConnected K) (d : ¬Unknotted K) :
    2 ≤ crossings K := by
  obtain ⟨_,_,_,h,_,j⟩ := standard_cover P
  have e : crossings K ≠ 1 :=
    fun v => d ((Graph.cover_simple_iff P h j).mp
      ((show HasProjection K 1 by rw [← v];exact (minimum P).1).one h j (P.isKnot i)))
  have := crossings_positive P i d
  omega

theorem crossings_three (P : Presentation K) (i : IsConnected K)
    (k : V.UnitVal (value P.coefficients)) (d : ¬Unknotted K) : 3 ≤ crossings K := by
  have y := crossings_two P i d
  obtain ⟨_,_,_,h,_,j⟩ := standard_cover P
  obtain ⟨x⟩ := (Periods.cover_local P).2.2.nonempty
  have v := (Periods.standard_unit_iff P i h j x).mp k
  have e : crossings K ≠ 2 :=
    fun z => d ((Graph.cover_simple_iff P h j).mp
      ((show HasProjection K 2 by rw [← z];exact (minimum P).1).perfect h j (P.isKnot i) x v))
  omega

end Jones.Arborescent.Pillow.Geometry.Screen
