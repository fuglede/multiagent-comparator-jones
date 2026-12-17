import ArborescentTopology.TriangleGenerators

/-!
# Free indecomposability for a three-fibre filling of unit determinant
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch Reduced Monoid CoprodI
attribute [local instance] Branched.two_pos

variable {A B D : Set Ball} {C : TangleCover Solid A} {F : TangleCover Solid B}
    {E : TangleCover Solid D} {x y z : V}

theorem FibreTriple.fixed {G : Type} [Group G] {a b t : G} (h : FibreTriple x y z a b t)
    (u : V.UnitVal (z.pair (x.sum y))) (l : x.q ≠ 0) (m : y.q ≠ 0) (n : z.q ≠ 0) :
    FixesFactor G := by
  intro F inst f _
  have p := congrArg f h.first
  have q := congrArg f h.second
  have r := congrArg f h.third
  rw [map_zpow,map_zpow] at p q
  rw [map_zpow,map_inv,map_mul,map_zpow] at r
  obtain ⟨i,c,⟨j,e⟩,⟨k,w⟩,⟨v,d⟩⟩ :=
    triangle_factor u l m n p q r (h.left.map f) (h.right.map f)
  let H := (of (M := F) (i := i)).range.comap ((MulAut.conj c).toMonoidHom.comp f)
  refine ⟨i,c,fun g => ?_⟩
  obtain ⟨α,β⟩ := h.generate H ⟨j,e.symm⟩ ⟨k,w.symm⟩ ⟨v,d.symm⟩ g
  exact ⟨α,β.symm⟩

theorem fixed_triple (p : Profile C.port x) (q : Profile F.port y) (r : Profile E.port z)
    (u : V.UnitVal (z.pair (x.sum y))) (l : x.q ≠ 0) (m : y.q ≠ 0) (n : z.q ≠ 0) :
    FixedLoops (filling (horizontal_sum C F) E).Space := by
  obtain ⟨a,b,t,h⟩ := triangle_generators p q r
  have s := cover_extension (attach_match C F) solid_extension solid_extension tube_extension
  have v := cover_extension (filling_match (horizontal_sum C F) E) s solid_extension torus_extension
  have := v.local_paths
  have := filling_connected (horizontal_sum C F) E
  have := PathConnectedSpace.of_locallyPathConnectedSpace
    (X := (filling (horizontal_sum C F) E).Space)
  exact fixed_at (h.fixed u l m n)

end Jones.Arborescent.Pillow.Geometry.Holonomy
