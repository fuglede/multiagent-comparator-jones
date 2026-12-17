import ArborescentTopology.BothHands

/-!
# Characterization of the spaces admitting a marked presentation of tensor level one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Examples Assembly Extremal

/-- This records the actual branch set and the trace used to compute
the degree-four connected tensor. The level is existential over presentations. -/
def HasTensorLevel (W : Type) [TopologicalSpace W] (ρ : Marks) (n : ℚ) :=
  ∃ (K : Set RoundThree) (r : W → RoundThree) (τ : W → W)
    (x y : Expr) (A B : Set Ball) (z : Jones.Arborescent.Tree.Presentation) (p : Picture z),
    BranchMap r τ K ∧ Standard τ ∧ Placed join x A ∧ Placed join y B ∧
    Ambient K (Three.round '' numerator A B) ∧ Trace ρ x y p ∧ LMO.connected z = n

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W} {ρ : Marks}

theorem tensor_of_factor (d : BranchMap r τ K) (j : Standard τ) (t : Factor K)
    (ρ : Marks) : HasTensorLevel W ρ 1 := by
  obtain ⟨i,_,P,_,h,w⟩ := ten_tiles t
  obtain ⟨z,p,u,_,l,e,f,_⟩ := Screen.reduction_bound P i.connected h ρ ⟨0,0⟩ ⟨0,0⟩
  have v : z.score.level = 1 := by omega
  rw [v,Int.cast_one] at l
  obtain ⟨A,a,m⟩ := P.left.placed
  obtain ⟨B,b,n⟩ := P.right.placed
  exact ⟨K,r,τ,_,_,_,_,z,p,d,j,a,b,P.realizes.trans
    ((numerator_relative m n).symm.transport Three.round),u,l⟩

theorem triple_tensor (b : Bool) (e : (tripleCover b).Space ≃ₜ W)
    (ρ : Marks) : HasTensorLevel W ρ 1 := by
  have h := Graph.transfer e (round_cover (piece (pairBox b)).cover (piece (five b)).cover)
  have a := Graph.standard_move e ((axial (pairBox b)).close (axial (five b)))
  refine tensor_of_factor h a ⟨Extremal.handSign b,?_,?_⟩ ρ
  · cases b
    · exact .inl rfl
    exact .inr rfl
  rw [signed_place]
  exact Screen.ambient_refl _

theorem hands_tensor (b c : Bool) (e : (twoHands b c).Space ≃ₜ W) (ρ : Marks) :
    HasTensorLevel W ρ 1 := by
  have h := Graph.transfer e (round_cover (piece (hand b)).cover (piece (turn3 (hand c))).cover)
  have a := Graph.standard_move e ((axial (hand b)).close (axial (turn3 (hand c))))
  obtain ⟨z,p,t,u⟩ := hands_trace b c ρ
  exact ⟨_,_,_,_,_,_,_,z,p,h,a,placed _,placed _,Screen.ambient_refl _,t,u⟩

theorem level_models_iff [CompactSpace W] [T2Space W] (ρ : Marks) :
    HasTensorLevel W ρ 1 ↔ LevelModels W := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,d,j,a,b,m,t,u⟩
    exact level_trace d j t a b m u
  rintro (⟨b,⟨e⟩⟩|⟨b,c,⟨e⟩⟩)
  · exact triple_tensor b e ρ
  exact hands_tensor b c e ρ

theorem level_one [CompactSpace W] [T2Space W] (s : HasTensorLevel W ρ 1) :
    (∃ b, Nonempty ((tripleCover b).Space ≃ₜ W)) ∨ TrefoilSplice W 1 := by
  rcases (level_models_iff ρ).mp s with h|⟨b,c,⟨e⟩⟩
  · exact .inl h
  exact .inr (two_trefoils b c e)

end Jones.Arborescent.Pillow.Geometry.Direct
