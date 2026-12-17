import ArborescentTopology.JoinHalves

/-!
# A meridional sum is the exterior of a connected sum in the round sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}
    (G : Realization (horizontal_sum C D).port verticalChart)

theorem sphere_cut {P : Punctured (chunk C false).Space}
    {Q : Punctured (chunk D true).Space}
    (a : Retains P C.port false (chunk C false).left (chunk C false).right)
    (b : Retains Q D.port true (chunk D true).left (chunk D true).right) :
    ∃ (f : (chunk C false).Space → RoundThree) (g : (chunk D true).Space → RoundThree),
      Joint P.edge Q.edge f g ∧ Spans f g ∧
      G.knot = Set.range (f ∘ P.strand) ∪ Set.range (g ∘ Q.strand) ∧
      (∀ v, f (P.edge (sidePoint v)) = G.first (C.port (belt true v))) ∧
      ∀ z, EndPoint z.val.2 → f (P.edge z) = G.ball false z.val := by
  obtain ⟨f,u,i,j⟩ := a.joint.map G.first_ball a.spans
  obtain ⟨g,v,k,l⟩ := b.joint.map G.second_ball b.spans
  have s (z : Shell) : f (P.edge z) = g (Q.edge z) := by
    rcases skin_cases z.prop with ⟨w,r⟩|r
    · rw [show z = sidePoint w from Subtype.ext r.symm,a.lateral,b.lateral,i,k]
      exact G.two_exteriors.touch w
    rw [a.ends z r,b.ends z r,j,l]
    exact (G.meet_balls false _ _).mpr ⟨rfl,r⟩
  refine ⟨f,g,⟨u,v,?_⟩,?_,?_,?_,?_⟩
  · intro p q
    constructor
    · intro h
      rcases a.spans p with ⟨x,rfl⟩|⟨z,rfl⟩ <;> rcases b.spans q with ⟨y,rfl⟩|⟨w,rfl⟩
      · rw [i,k,G.two_exteriors.meet] at h
        obtain ⟨t,rfl,rfl⟩ := h
        exact ⟨sidePoint t,(a.lateral t).symm,(b.lateral t).symm⟩
      · rw [i,l] at h
        obtain ⟨t,rfl,rfl,e⟩ := G.cross_first h
        exact ⟨sidePoint t,(a.lateral t).symm,(b.ends (sidePoint t) e).symm⟩
      · rw [j,k] at h
        obtain ⟨t,rfl,rfl,e⟩ := G.cross_second h.symm
        exact ⟨sidePoint t,(a.ends (sidePoint t) e).symm,(b.lateral t).symm⟩
      rw [j,l] at h
      obtain ⟨rfl,e⟩ := (G.meet_balls false _ _).mp h
      exact ⟨⟨z,.inr e⟩,(a.ends ⟨z,.inr e⟩ e).symm,(b.ends ⟨z,.inr e⟩ e).symm⟩
    rintro ⟨z,rfl,rfl⟩
    exact s z
  · intro p
    rcases G.pieces p with (⟨x,rfl⟩|⟨z,rfl⟩)|(⟨y,rfl⟩|⟨w,rfl⟩)
    · exact .inl ⟨_,i x⟩
    · exact .inl ⟨_,j z⟩
    · exact .inr ⟨_,k y⟩
    exact .inr ⟨_,l w⟩
  · have c : f ∘ P.strand = G.ball false ∘ axis := by
      funext t
      rw [Function.comp_apply,a.arc,j,Function.comp_apply]
    have d : g ∘ Q.strand = G.ball true ∘ axis := by
      funext t
      rw [Function.comp_apply,b.arc,l,Function.comp_apply]
    rw [c,d]
    exact G.arc_pair false
  · intro w
    rw [a.lateral,i]
    rfl
  intro z e
  rw [a.ends z e,j]

theorem connected_sum (E : Realization C.port verticalChart)
    (F : Realization D.port verticalChart) : KnotSum G.knot E.knot F.knot := by
  obtain ⟨P,a,h⟩ := puncture E false
  obtain ⟨Q,b,t⟩ := puncture F true
  obtain ⟨f,g,r,v,j,_⟩ := sphere_cut G a b
  exact ⟨_,_,_,_,P,Q,f,g,h,t,r,v,j⟩

end Jones.Arborescent.Pillow.Geometry.Direct
