import ArborescentTopology.TriangleCommutator

/-!
# Finiteness of the cover group excludes a hyperbolic triangle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
attribute [local instance] Branched.two_pos

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y] [T2Space Z]
    {A B D : Set Ball} {C : TangleCover X A} {F : TangleCover Y B} {E : TangleCover Z D}
    {x y z : V}

theorem finite_triple (s : LocalExtension X) (t : LocalExtension Y) (u : LocalExtension Z)
    (p : Profile C.port x) (q : Profile F.port y) (r : Profile E.port z)
    (l : 2 ≤ x.q.natAbs) (m : 2 ≤ y.q.natAbs) (n : 2 ≤ z.q.natAbs)
    (k : FiniteLoops (filling (horizontal_sum C F) E).Space) :
    ¬ Triangle.Hyperbolic x.q.natAbs y.q.natAbs z.q.natAbs := by
  intro h
  obtain ⟨g,f,a,b,d,v⟩ := Triangle.infinite_actions l m n h
  obtain ⟨A,i,j⟩ := large_representation p true a
  obtain ⟨B,h,o⟩ := large_representation q false b
  obtain ⟨T,w,r⟩ := large_representation r true (g := (f*g)⁻¹) (by rw [inv_pow,d,inv_one])
  obtain ⟨L,α,β,e,c⟩ := annular_range s t A B (j.trans o.symm)
  rw [i,h] at α
  obtain ⟨M,Z⟩ := filling_range (cover_extension (attach_match C F) s t tube_extension) u L T
    (by rw [α,w,inv_inv]) (by rw [β,j,r])
  have left : g ∈ L.range := e ⟨_,i⟩
  have right : f ∈ L.range := c ⟨_,h⟩
  have z : Triangle.commutator g f ∈ L.range :=
    L.range.mul_mem (L.range.mul_mem left right) (L.range.inv_mem (L.range.mul_mem right left))
  obtain ⟨p,r⟩ := z
  let P := filling (horizontal_sum C F) E
  have := k (P.left (P.l (side false start)))
  obtain ⟨n,d,w⟩ := finite_order M ⟨_,(Z p).trans r⟩
  exact v n d w

end Jones.Arborescent.Pillow.Geometry.Holonomy
