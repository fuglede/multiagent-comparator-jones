import ArborescentTopology.TidyGroups

/-!
# Obstruction to a two-sided decomposition through the fundamental group of the cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Holonomy Reduced Three Extremal

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W} {A B : Set Ball}

theorem simple_at [PathConnectedSpace W] {x : W}
    (h : Subsingleton (FundamentalGroup W x)) : SimplyConnectedSpace W := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun y p => ?_⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y
  have := e.surjective.subsingleton
  apply _root_.Path.Homotopic.Quotient.eq.mp
  exact congrArg FundamentalGroup.toPath (Subsingleton.elim
    (FundamentalGroup.fromPath (.mk p)) 1)

variable [CompactSpace W] [T2Space W]

theorem fixed_cut {U : Piece A} {V : Piece B}
    (a : Axial U.cover) (b : Axial V.cover)
    (s : LocalExtension U.X) (t : LocalExtension V.X)
    (d : BranchMap r τ K) (j : Standard τ) (h : FixedLoops W)
    (m : Ambient K (closeCap (join A B))) :
    HasSimpleCover (closeCap A) ∨ HasSimpleCover (closeCap B) := by
  obtain ⟨F,k⟩ := axial_cap (v := ⟨0,1⟩) ⟨0,1,rfl⟩
  let L : Piece (Ball.slope ⟨0,1⟩) := ⟨Solid,F.cover⟩
  obtain ⟨_,u,_⟩ := presented_cover (U.sum V).cover F.cover m
  obtain ⟨e,_⟩ := Comparison.unique u d ((a.sum b).close k) j
  have : PathConnectedSpace (filling U.cover F.cover).Space :=
    filling_paths (U := U) (V := L) s solid_extension
  have : PathConnectedSpace (filling V.cover F.cover).Space :=
    filling_paths (U := V) (V := L) t solid_extension
  obtain ⟨i⟩ := vertical_product s t U.cover V.cover F
  rcases FixesFactor.indecomposable (h.move e _) i with l|r
  · exact .inl ⟨_,_,inferInstance,inferInstance,_,_,round_cover U.cover F.cover,a.close k,
      simple_at l⟩
  exact .inr ⟨_,_,inferInstance,inferInstance,_,_,round_cover V.cover F.cover,b.close k,
    simple_at r⟩

theorem uncap_presented (a : Collared A) (P : Presentation (closeCap A)) :
    ∃ U : Piece A, Axial U.cover ∧ LocalExtension U.X := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  exact Comparison.uncap a d j (closure_extension P)

/-- The cuts are not required to be visible in the given diagram. -/
def PresentedPrime (K : Set RoundThree) :=
  ¬ Unknotted K ∧ ∀ {A B}, Collared A → Collared B → Ambient K (closeCap (join A B)) →
    Presentation (closeCap A) → Presentation (closeCap B) →
    Unknotted (closeCap A) ∨ Unknotted (closeCap B)

theorem prime_of_fixed (d : BranchMap r τ K) (j : Standard τ)
    (h : FixedLoops W) (u : ¬ Unknotted K) : PresentedPrime K := by
  refine ⟨u,?_⟩
  intro A B a b m P Q
  obtain ⟨U,p,s⟩ := uncap_presented a P
  obtain ⟨V,q,t⟩ := uncap_presented b Q
  exact (fixed_cut (U := U) (V := V) p q s t d j h m).imp
    (simple_iff P).mp (simple_iff Q).mp

end Jones.Arborescent.Pillow.Geometry.Direct
