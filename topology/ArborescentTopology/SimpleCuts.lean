import ArborescentTopology.VerticalTransport

/-!
# Simple connectivity passes through vertical cuts and forces an empty reduction
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Redraw Extremal Holonomy
open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree

variable {K : Set RoundThree} {x y : Expr} {A B : Set Ball}

theorem simple_cuts (a : Placed join x A) (b : Placed join y B)
    (u : HasSimpleCover K) (m : Ambient K (closeCap (join A B))) :
    HasSimpleCover (closeCap A) ∧ HasSimpleCover (closeCap B) := by
  obtain ⟨U,p⟩ := prepare a
  obtain ⟨V,q⟩ := prepare b
  obtain ⟨F,k,e⟩ := marked_cap verticalMark (by decide)
  let L : Piece (Ball.slope ⟨0,1⟩) := ⟨Solid,F.cover⟩
  have t := u.filling (U := U.sum V) (V := L) m (p.axial.sum q.axial) k
  have s := extend_sum (U := U) (Q := V) p.localExt q.localExt
  have r : Generated (horizontal_sum U.cover V.cover) false :=
    generated_of_simple (C := horizontal_sum U.cover V.cover) s
      solid_extension F.profile t
  obtain ⟨l,d⟩ := Generated.parts p.localExt q.localExt r
  exact ⟨⟨_,_,inferInstance,inferInstance,_,_,round_cover U.cover F.cover,p.axial.close k,
      simple_of_generated (B := F) p.localExt e l⟩,
    ⟨_,_,inferInstance,inferInstance,_,_,round_cover V.cover F.cover,q.axial.close k,
      simple_of_generated (B := F) q.localExt e d⟩⟩

variable {ρ : Marks} {z : Jones.Arborescent.Tree.Presentation} {p : Picture z}

theorem simple_trace (h : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (u : HasSimpleCover K) (m : Ambient K (Three.round '' numerator A B)) : z.trivial := by
  induction h generalizing A B K with
  | root r _ ih =>
    obtain ⟨D,E,i,j,t⟩ := root_motion r a b
    exact ih i j u (m.trans (t.transport Three.round))
  | wind l v f _ ih =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,t⟩ := wind_motion x y z l v f
    exact ih g y u (m.trans ((k.trans t).transport Three.round))
  | split l v _ _ ih jh =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    rw [vertical_leaf z l v] at k
    obtain ⟨j,t⟩ := simple_cuts x y u (m.trans (k.transport Three.round))
    exact ⟨ih x infinity j (Screen.ambient_refl _),jh y infinity t (Screen.ambient_refl _)⟩
  | base => exact True.intro
  | @triple _ _ _ _ _ _ l n o i j w e f g =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    exact (triple_frame x y z i j w e f g l n o (m.trans (k.transport Three.round)) u).elim
  | edge i j _ _ =>
    obtain ⟨_,_,_,_,_,_,d,k,r⟩ := u
    exact ((reduced_torus i j a b m d k).not_simply_connected r).elim

end Jones.Arborescent.Pillow.Geometry.Direct
