import ArborescentTopology.SplitPieces

/-!
# The cover group of an arbitrary collared sum is the free product of the capped cover groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Reduced

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {A B : Set Ball}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {s : X → RoundThree} {δ : X → X}
    {t : Y → RoundThree} {η : Y → Y}

theorem compare_loops [PathConnectedSpace W] (d : BranchMap r τ K) (j : Standard τ)
    (p : BranchMap s δ K) (q : Standard δ) (u : X) (v : W) :
    Nonempty (FundamentalGroup X u ≃* FundamentalGroup W v) := by
  obtain ⟨e,_⟩ := Comparison.unique p d q j
  obtain ⟨i⟩ := Alexander.loop_equivalence e u
  exact ⟨i.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _)⟩

theorem product_of_cut (a : Collared A) (b : Collared B)
    (m : Ambient K (closeCap (join A B))) (d : BranchMap r τ K) (j : Standard τ)
    (l : LocalExtension W) (p : BranchMap s δ (closeCap A)) (q : Standard δ)
    (p' : BranchMap t η (closeCap B)) (q' : Standard η) (u : X) (v : Y) (w : W) :
    Nonempty (FreeJoin (FundamentalGroup X u) (FundamentalGroup Y v)
      (FundamentalGroup W w)) := by
  obtain ⟨⟨U,α,S⟩,⟨V,β,T⟩⟩ := split_pieces a b m d j l
  obtain ⟨F,k⟩ := axial_cap (v := ⟨0,1⟩) ⟨0,1,rfl⟩
  let L : Piece (Ball.slope ⟨0,1⟩) := ⟨Solid,F.cover⟩
  obtain ⟨_,f,_⟩ := presented_cover (U.sum V).cover F.cover m
  have : PathConnectedSpace (filling U.cover F.cover).Space :=
    filling_paths (U := U) (V := L) S solid_extension
  have : PathConnectedSpace (filling V.cover F.cover).Space :=
    filling_paths (U := V) (V := L) T solid_extension
  have : PathConnectedSpace (filling (U.sum V).cover F.cover).Space :=
    filling_paths (U := U.sum V) (V := L) (extend_sum (U := U) (Q := V) S T) solid_extension
  obtain ⟨i⟩ := vertical_product S T U.cover V.cover F
  refine ⟨i.transport ?_ ?_ ?_⟩
  · exact (compare_loops (round_cover U.cover F.cover) (α.close k) p q u _).some
  · exact (compare_loops (round_cover V.cover F.cover) (β.close k) p' q' v _).some
  exact (compare_loops f ((α.sum β).close k) d j w _).some.symm

end Jones.Arborescent.Pillow.Geometry.Direct
