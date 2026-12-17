import ArborescentTopology.OffDimension

/-!
# A spanning affine representation in dimension eight per signed factor
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly Patch
open Screen Screen.Coloring Module

variable {K L : Set RoundThree} {n m : ℤ} {c : ℕ}

theorem BallFactors.dimension (a : BallFactors K n) : Dimension K (8*n) := by
  induction a with
  | empty h =>
    refine ⟨Coloring.Null,inferInstance,inferInstance,inferInstance,neutral,?_,
      fun x _ => Subsingleton.elim x 0,neutral_rich h⟩
    rw [Module.finrank_pi,Fintype.card_fin]
    norm_num
  | single h =>
    refine ⟨Eight.Vec,inferInstance,inferInstance,inferInstance,Eight.rot,?_,
      fun _ e => Eight.fixed e,Eight.factor h⟩
    rw [Eight.rank]
    norm_num
  | pair s h t l r =>
    rw [mul_add]
    exact Dimension.add s l r h.admissible t.admissible

theorem BallFactors.circle (a : BallFactors K n) : IsCircle K := by
  cases a with
  | empty h => exact (KnotCounts.empty h).cover.1
  | single h => exact (ten_tiles h).1
  | pair s _ _ => exact s.1

theorem BallFactors.ten_lower (a : BallFactors K n) (p : HasProjection K c) :
    10*n ≤ (c : ℤ) := by
  obtain ⟨W,_,_,_,_,_,d,j,t,h⟩ := a.admissible
  obtain ⟨w⟩ := h.nonempty
  have b := a.group d j t w
  cases c with
  | zero =>
    have := p.simple d j a.circle.connected
    have := b.unique (.empty inferInstance)
    omega
  | succ c =>
    obtain ⟨L,⟨H,_,rfl⟩,P⟩ := p
    have := b.fg
    obtain ⟨e⟩ := a.circle.image (H.atTime 1)
    obtain ⟨D⟩ := P.list
    obtain ⟨π,k⟩ := D.order e (Nat.succ_pos _)
    have := P.seifert_rank (Nat.succ_pos _) k (d.transport _) j w
    have := b.rank
    obtain ⟨E,_,_,_,T,z,_,u⟩ := a.dimension
    have := (u.represents.transport (H.atTime 1)).bound P (Nat.succ_pos _) k
    omega

end Jones.Arborescent.Pillow.Geometry.Direct
