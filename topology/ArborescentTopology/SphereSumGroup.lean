import ArborescentTopology.SphereExchangeGroup

/-!
# Connected sums by cutting along a sphere and restoring each space with a ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Three Periods Holonomy Comparison

variable {X Y W U V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [TopologicalSpace U] [TopologicalSpace V] {i : Boundary → U}

def Restored (i : Boundary → U) (X : Type) [TopologicalSpace X] :=
  ∃ (f : U → X) (g : Ball → X), Joint i (Ball.pt 1) f g ∧ Spans f g

def SphereSum (W X Y : Type) [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] :=
  ∃ (U V : Type) (_ : TopologicalSpace U) (_ : TopologicalSpace V)
    (_ : CompactSpace U) (_ : CompactSpace V) (_ : T2Space U) (_ : T2Space V)
    (i : Boundary → U) (j : Boundary → V) (f : U → W) (g : V → W),
    IsEmbedding i ∧ IsEmbedding j ∧ Joint i j f g ∧ Spans f g ∧ Restored i X ∧ Restored j Y

theorem Restored.move (s : Restored i X) (e : X ≃ₜ Y) : Restored i Y := by
  obtain ⟨f,g,a,b⟩ := s
  refine ⟨e ∘ f,e ∘ g,⟨e.isEmbedding.comp a.left,e.isEmbedding.comp a.right,?_⟩,?_⟩
  · intro x y
    exact e.injective.eq_iff.trans (a.meet _ _)
  intro w
  obtain ⟨x,rfl⟩ := e.surjective w
  exact (b x).imp (fun ⟨u,h⟩ => ⟨u,congrArg e h⟩) (fun ⟨v,h⟩ => ⟨v,congrArg e h⟩)

theorem SphereSum.move {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (s : SphereSum W X Y) (e : X ≃ₜ S) (d : Y ≃ₜ T) : SphereSum W S T := by
  obtain ⟨U,V,a,b,c,k,l,j,i,m,f,g,u,v,t,r,p,q⟩ := s
  exact ⟨U,V,a,b,c,k,l,j,i,m,f,g,u,v,t,r,p.move e,q.move d⟩

theorem Restored.group [CompactSpace U] [T2Space U] [ConnectedSpace U]
    [T2Space X] [PathConnectedSpace X] (h : Restored i X) (e : IsEmbedding i)
    (a : LocalExtension U) (b : LocalExtension X) (o : Boundary) (x : X) :
    Nonempty (FundamentalGroup U (i o) ≃* FundamentalGroup X x) := by
  obtain ⟨f,g,u,v⟩ := h
  have := simple_ball
  obtain ⟨F⟩ := sphere_seam e edge_embedding u v a ball_local b o
  obtain ⟨G⟩ := F.unit_right inferInstance
  exact ⟨G.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _)⟩

theorem SphereSum.group [T2Space W] [T2Space X] [T2Space Y] [PathConnectedSpace W]
    [PathConnectedSpace X] [PathConnectedSpace Y] (s : SphereSum W X Y)
    (a : LocalExtension W) (b : LocalExtension X) (c : LocalExtension Y) (x : X) (y : Y) (w : W) :
    Nonempty (FreeJoin (FundamentalGroup X x) (FundamentalGroup Y y) (FundamentalGroup W w)) := by
  obtain ⟨U,V,_,_,_,_,_,_,i,j,f,g,u,v,t,r,p,q⟩ := s
  have := boundary_simple
  have := t.connected_side r u.continuous
  have := t.exchange.connected_side r.exchange v.continuous
  have e := t.cut_extension r u a boundary_extension
  have d := t.exchange.cut_extension r.exchange v a boundary_extension
  let o := mark (false,false)
  obtain ⟨H⟩ := sphere_seam u v t r e d a o
  obtain ⟨l⟩ := p.group u e b o x
  obtain ⟨k⟩ := q.group v d c o y
  exact ⟨H.transport l.symm k.symm (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _)⟩

end Jones.Arborescent.Pillow.Geometry.Graph
