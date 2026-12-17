import ArborescentTopology.UpperGenerators

/-!
# One or two upper pieces and simple connectivity of the double
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}
    {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E} {A B : Set W}

open Holonomy

namespace Layer.Caps

variable {L : Layer K} {C : Caps L} {n : ℕ}

variable [CompactSpace W] [T2Space W]

theorem Upper.one (U : C.Upper 1) (h : BranchMap r τ K) (j : Standard τ) :
    SimplyConnectedSpace W := by
  have := (j.manifold h L.connected.nonempty).paths
  obtain ⟨x⟩ := (inferInstance : Nonempty W)
  obtain ⟨f,d⟩ := U.generators h j x
  rw [Set.range_eq_empty,Subgroup.closure_empty] at d
  have v (g : FundamentalGroup W x) : g = 1 :=
    Subgroup.mem_bot.mp ((Subgroup.eq_top_iff' _).mp d g)
  exact Direct.simple_at (x := x) ⟨fun g k => (v g).trans (v k).symm⟩

theorem Upper.two (U : C.Upper 2) (h : BranchMap r τ K) (j : Standard τ) (x : W) :
    IsCyclic (FundamentalGroup W x) := by
  obtain ⟨f,d⟩ := U.generators h j x
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨f 0,top_unique ?_⟩
  rw [← d]
  rw [Subgroup.zpowers_eq_closure,Set.range_eq_singleton (y := f 0)
    (fun k => congrArg f (Subsingleton.elim k 0))]

theorem Upper.perfect (U : C.Upper 2) (h : BranchMap r τ K) (j : Standard τ) (x : W)
    (a : Subsingleton (Group.Abelianization (FundamentalGroup W x))) : SimplyConnectedSpace W := by
  have := (j.manifold h L.connected.nonempty).paths
  have := U.two h j x
  have := IsCyclic.isMulCommutative (α := FundamentalGroup W x)
  apply Direct.simple_at (x := x)
  constructor
  intro g k
  have v := congrArg (Group.Abelianization.lift (MonoidHom.id (FundamentalGroup W x)))
    (Subsingleton.elim (Group.Abelianization.of g) (Group.Abelianization.of k))
  rwa [Group.Abelianization.lift_apply_of,Group.Abelianization.lift_apply_of] at v

end Layer.Caps

end Jones.Arborescent.Pillow.Geometry.Comparison
