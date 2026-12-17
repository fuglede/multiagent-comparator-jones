import ArborescentTopology.CountFactors

/-!
# Finite factor counts for standard covers with perfect fundamental group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {K L M J : Set RoundThree} {i j m n m' n' : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

open Graph (SphereFactors SphereSum)
open Comparison (ball_lift ball_product)

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

open Reduced (GroupCounts HasFive FiveIndex)

theorem ComponentGroups.counts {G : Type} [Group G] (a : ComponentGroups G s) :
    GroupCounts G (components s) (sphericalCount s) := by
  obtain ⟨D,t⟩ := a
  have v (x) : Parts235 (atComponent s x) ↔
      Nonempty ((D.part ((Equiv.refl _) x)).carrier ≃* Five.Group5) :=
    ((t x).five_iff (one_component s x)).symm
  have e : Spherical s ≃ FiveIndex D := Equiv.subtypeEquiv (Equiv.refl _) v
  exact ⟨_,finite_components s,D,by rw [card_components],congrArg Int.ofNat (Nat.card_congr e)⟩

/-- This condition includes no choice of diagram or reduction of the knot. -/
def CoverCounts (K : Set RoundThree) (n m : ℤ) :=
  IsCircle K ∧ ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (f : X → RoundThree) (δ : X → X) (x : X), BranchMap f δ K ∧ Standard δ ∧
    Subsingleton (Group.Abelianization (FundamentalGroup X x)) ∧
    GroupCounts (FundamentalGroup X x) n m

theorem CoverCounts.admit (a : CoverCounts K n m) : AdmissibleCover K := by
  obtain ⟨u,_,_,_,_,_,_,_,p,i,_⟩ := a
  exact Comparison.admissible p i u.connected.nonempty

theorem CoverCounts.group (a : CoverCounts K n m) (d : BranchMap r τ K)
    (j : Standard τ) (w : W) :
    Subsingleton (Group.Abelianization (FundamentalGroup W w)) ∧
      GroupCounts (FundamentalGroup W w) n m := by
  obtain ⟨u,_,_,_,_,_,_,x,p,i,t,c⟩ := a
  have := (j.manifold d u.connected.nonempty).paths
  obtain ⟨e⟩ := compare_loops d j p i x w
  refine ⟨perfect_of_maps ?_,c.move e⟩
  intro H _ f y
  obtain ⟨z,rfl⟩ := e.surjective y
  exact perfect_map t (f.comp e.toMonoidHom) z

theorem CoverCounts.unique (a : CoverCounts K n m) (b : CoverCounts K n' m') :
    n = n' ∧ m = m' := by
  obtain ⟨_,_,_,_,_,_,_,x,p,i,_,c⟩ := a
  exact c.unique (b.group p i x).2

theorem CoverCounts.bounds (a : CoverCounts K n m) : 0 ≤ m ∧ m ≤ n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,c⟩ := a
  exact c.bounds

theorem CoverCounts.move (a : CoverCounts K n m) (h : Ambient K L) : CoverCounts L n m := by
  obtain ⟨u,_,_,_,_,_,_,x,p,i,t,c⟩ := a
  have b := u.motion h
  obtain ⟨H,_,e⟩ := h
  have k := p.transport (H.atTime 1)
  rw [e] at k
  exact ⟨b,_,_,inferInstance,inferInstance,_,_,x,k,i,t,c⟩

theorem KnotCounts.cover (a : KnotCounts K n m) : CoverCounts K n m := by
  obtain ⟨P,_,_,_,h,u,t,rfl,rfl⟩ := a
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨w⟩ := (cover_local P).2.2.nonempty
  have v := P.isKnot h
  exact ⟨v,_,_,inferInstance,inferInstance,_,_,w,d,j,
    (knot_iff P d j w).mpr ⟨v,u⟩,(presented_groups P d j w t).counts⟩

theorem CoverCounts.presented (a : CoverCounts K n m) (P : Presentation K) :
    KnotCounts K n m := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨w⟩ := (cover_local P).2.2.nonempty
  obtain ⟨v,u⟩ := (knot_iff P d j w).mp (a.group d j w).1
  obtain ⟨_,_,b⟩ := knot_counts P v.connected u
  obtain ⟨rfl,rfl⟩ := a.unique b.cover
  exact b

end Jones.Arborescent.Pillow.Geometry.Direct
