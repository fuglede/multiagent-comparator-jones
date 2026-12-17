import ArborescentTopology.PerfectFive

/-!
# Recognizing signed pretzels and reading the tensor directly from a finite group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {ρ : Marks}
    {z : Jones.Arborescent.Tree.Presentation} {p : Assembly.Picture z}

theorem cover_paths (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ) :
    PathConnectedSpace W := by
  obtain ⟨e⟩ := Comparison.presented P d j (Screen.ambient_refl _)
  have := (cover_local P).2.2
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

theorem finite_order_tensor (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (x : W) (h : Finite (FundamentalGroup W x)) (t : Trace ρ P.left.raw P.right.raw p) :
    (Nat.card (FundamentalGroup W x) : ℚ) = 1 + 119 * LMO.connected z := by
  have := cover_paths P d j
  rcases finite_tensor P d j (finite_at_base h) t with ⟨v,u⟩|⟨v,u⟩
  · have := (Graph.cover_simple_iff P d j).mpr u
    rw [Nat.card_unique,v]
    norm_num
  obtain ⟨e⟩ := factor_surgery d j u
  rw [(surgery_group e x).2,v]
  norm_num

theorem finite_perfect (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (x : W) (h : Finite (FundamentalGroup W x))
    (a : Subsingleton (Group.Abelianization (FundamentalGroup W x))) :
    Unknotted K ∨ Factor K := by
  obtain ⟨i,u⟩ := (Periods.knot_iff P d j x).mp a
  obtain ⟨_,_,t,_⟩ := Screen.reduction_bound P i.connected u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  have := cover_paths P d j
  exact (finite_tensor P d j (finite_at_base h) t).imp And.right And.right

theorem factor_group_iff (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (x : W) : Factor K ↔ Nonempty (FundamentalGroup W x ≃* Five.Group5) := by
  constructor
  · intro l
    obtain ⟨e⟩ := factor_surgery d j l
    exact (surgery_group e x).1
  rintro ⟨g⟩
  rcases finite_perfect P d j x (Finite.of_injective _ g.injective) (five_perfect g) with u|u
  · have := (Graph.cover_simple_iff P d j).mpr u
    have H := (Nat.card_congr g.toEquiv).trans Five.order
    rw [Nat.card_unique] at H
    contradiction
  exact u

theorem factor_iff (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ) :
    Factor K ↔ Nonempty (W ≃ₜ trefoilSurgery.Space) := by
  refine ⟨factor_surgery d j,?_⟩
  rintro ⟨e⟩
  have := cover_paths P d j
  obtain ⟨x⟩ := (inferInstance : Nonempty W)
  exact (factor_group_iff P d j x).mpr (surgery_group e x).1

end Jones.Arborescent.Pillow.Geometry.Direct
