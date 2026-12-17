import ArborescentTopology.CutProduct

/-!
# Van Kampen for a separating simply connected compact seam
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Graph Reduced

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]
    [ConnectedSpace X] [ConnectedSpace Y]

theorem simply_connected_seam [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (P : Ports Z X Y) [PathConnectedSpace P.Space]
    (s : LocalExtension X) (t : LocalExtension Y) (u : LocalExtension P.Space) (o : Z) :
    Nonempty (FreeJoin (FundamentalGroup X (P.l o)) (FundamentalGroup Y (P.r o))
      (FundamentalGroup P.Space (P.left (P.l o)))) := by
  let L := FundamentalGroup.map (leftSide P) (P.l o)
  let R := based (rightSide P) (P.seam o)
  refine ⟨L,R,?_,?_⟩
  · intro H α β g
    have := u.local_paths
    obtain ⟨w,J⟩ := of_representation (MonoidHom.id (FundamentalGroup P.Space (P.left (P.l o))))
    have a (p : Route (P.l o) (P.l o)) : w.val (p.map (leftSide P)) ∈ H :=
      α ⟨FundamentalGroup.fromPath p,(J _).symm⟩
    have b (p : Route (P.r o) (P.r o)) : w.val (p.map (rightSide P)) ∈ H :=
      β ⟨FundamentalGroup.fromPath p,(J _).symm.trans (based_val (rightSide P) (P.seam o) w _)⟩
    exact (show w.val g.toPath = g from J _) ▸ seam_generates P s t u o w H a b g.toPath
  intro G _ a b
  obtain ⟨w,l,r⟩ := extend_loops P s t o a b (fun p => by
    rw [Subsingleton.elim p 1,map_one,map_one]
    exact (map_one a).trans (map_one b).symm)
  exact ⟨w.loops _,fun g => l g.toPath,
    fun g => (based_val (rightSide P) (P.seam o) w g).trans (r g.toPath)⟩

variable {W : Type} [TopologicalSpace W] [T2Space W] [PathConnectedSpace W]
    {l : Boundary → X} {r : Boundary → Y} {f : X → W} {g : Y → W}

theorem sphere_seam (p : IsEmbedding l) (q : IsEmbedding r)
    (a : Joint l r f g) (b : Spans f g)
    (s : LocalExtension X) (t : LocalExtension Y) (u : LocalExtension W) (o : Boundary) :
    Nonempty (FreeJoin (FundamentalGroup X (l o)) (FundamentalGroup Y (r o))
      (FundamentalGroup W (f (l o)))) := by
  let P : Ports Boundary X Y := ⟨l,r,p,q⟩
  obtain ⟨e,h,_⟩ := (ports P).equivalence a P.sides b
  have v := u.retract e.symm.continuous e.continuous e.symm_apply_apply
  have := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have := Comparison.boundary_simple
  have := Comparison.boundary_extension.local_paths
  obtain ⟨J⟩ := simply_connected_seam P s t v o
  obtain ⟨k⟩ := Alexander.loop_equivalence e (P.left (P.l o))
  exact ⟨J.transport (.refl _) (.refl _) (k.trans (pointEquiv (h _)))⟩

theorem fixed_sphere (p : IsEmbedding l) (q : IsEmbedding r)
    (a : Joint l r f g) (b : Spans f g)
    (s : LocalExtension X) (t : LocalExtension Y) (u : LocalExtension W) (h : FixedLoops W) :
    SimplyConnectedSpace X ∨ SimplyConnectedSpace Y := by
  obtain ⟨J⟩ := sphere_seam p q a b s t u (mark (false,false))
  have := s.local_paths
  have := t.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Y)
  exact (FixesFactor.indecomposable (h _) J).imp Direct.simple_at Direct.simple_at

end Jones.Arborescent.Pillow.Geometry.Holonomy
