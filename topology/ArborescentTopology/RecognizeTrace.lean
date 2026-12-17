import ArborescentTopology.CoverRecursion

/-!
# Characterizing traces of signed (2,3,5) sums by the fundamental group alone
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Assembly Redraw

variable {K : Set RoundThree} {x y : Expr} {A B : Set Ball} {ρ : Marks}
    {z : Jones.Arborescent.Tree.Presentation} {p : Picture z}

theorem recognize_trace (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) :
    AllRecognize K (Parts235 z) z.score.level.toNat := by
  induction t generalizing A B K with
  | root r _ ih =>
    obtain ⟨D,E,i,k,u⟩ := root_motion r a b
    exact ih i k (m.trans (u.transport Three.round))
  | wind l v f _ ih =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,u⟩ := wind_motion x y z l v f
    exact ih g y (m.trans ((k.trans u).transport Three.round))
  | @split _ _ _ _ s t p q u v _ _ ih jh =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    rw [vertical_leaf z u v] at k
    have l : AllRecognize (closeCap D) (Parts235 s) s.score.level.toNat :=
      ih (K := closeCap D) x infinity (Screen.ambient_refl _)
    have r : AllRecognize (closeCap E) (Parts235 t) t.score.level.toNat :=
      jh (K := closeCap E) y infinity (Screen.ambient_refl _)
    have i := (s.bounds (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid).1.1
    have j := (t.bounds (q.draw ⟨0,0⟩ ⟨0,0⟩).1.valid).1.1
    change AllRecognize K (Parts235 s ∧ Parts235 t) (s.score.level + t.score.level).toNat
    rw [Int.toNat_add i j]
    exact recognize_split x y l r (m.trans (k.transport Three.round))
  | base h t u =>
    exact recognize_trivial (m.trans (circle_sound (Moves.two h t u) _ _ a b))
  | @triple _ _ _ _ v f l n o i u w e g h =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    have a := m.trans (k.transport Three.round)
    intro X _ _ _ _ _ d j
    by_cases q : Connector.Poincare v
    · obtain ⟨s,t,b⟩ := signed_triple x y z i u w e g h q
      have R := recognize_factor (K := K) ⟨s,t,a.trans (b.transport Three.round)⟩ d j
      have p := ((Picture.single f l n o).draw ⟨0,0⟩ ⟨0,0⟩).1.valid
      rw [(Connector.first_iff p).mpr q]
      exact ⟨⟨fun _ => q,fun _ => R.1.mpr True.intro⟩,fun _ => R.2 True.intro⟩
    exact ⟨⟨fun H => restricted_frame d j H x y z i u w e g h l n o a,fun v => (q v).elim⟩,
      fun v => (q v).elim⟩
  | edge i l _ _ =>
    intro X _ _ _ _ _ d j
    have u := reduced_torus i l a b m d j
    exact ⟨⟨fun H => H.no_torus u,fun h => False.elim h⟩,fun h => False.elim h⟩

end Jones.Arborescent.Pillow.Geometry.Direct
