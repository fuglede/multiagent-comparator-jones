import ArborescentTopology.TriangleTriple

/-!
# Nontrivial fundamental groups for cyclic closures of three large boxes
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {A B : Set Ball}
    {C : TangleCover X A} {D : TangleCover Y B}

variable {G : Type} [Group G]

omit [CompactSpace X] [T2Space X] in
theorem large_representation {v : V} (p : Profile C.port v) (i : Bool)
    {g : G} (t : g ^ v.q.natAbs = 1) :
    ∃ a : AtPort C i →* G, a (across C i) = g ∧ a (around C i) = 1 := by
  obtain ⟨l,m,h⟩ := p.primitive
  have e : g ^ v.q = 1 := by
    rw [← zpow_natCast,Int.natCast_natAbs] at t
    rcases le_total 0 v.q with z|z
    · rwa [abs_of_nonneg z] at t
    rwa [abs_of_nonpos z,zpow_neg,inv_eq_one] at t
  obtain ⟨a,x,y⟩ := cyclic_representation p i (g ^ (-m))
  refine ⟨a,?_,?_⟩
  · rw [x,← zpow_mul,show -m * -v.p = 1 - v.q*l by grind,zpow_sub,zpow_one,zpow_mul,
      e,one_zpow,inv_one,mul_one]
  rw [y,← zpow_mul,mul_comm,zpow_mul,e,one_zpow]

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {F : Set Ball} {E : TangleCover Z F} {x y z : V}

theorem triple_obstruction (s : LocalExtension X) (t : LocalExtension Y) (u : LocalExtension Z)
    (p : Profile C.port x) (q : Profile D.port y) (r : Profile E.port z)
    (l : 2 ≤ x.q.natAbs) (m : 2 ≤ y.q.natAbs) (n : 2 ≤ z.q.natAbs) :
    ¬ SimplyConnectedSpace (filling (horizontal_sum C D) E).Space := by
  intro k
  obtain ⟨g,f,a,b,d,v⟩ := Triangle.generators l m n
  obtain ⟨A,i,j⟩ := large_representation p true a
  obtain ⟨B,h,o⟩ := large_representation q false b
  obtain ⟨T,w,r⟩ := large_representation r true (g := (f*g)⁻¹) (by rw [inv_pow,d,inv_one])
  obtain ⟨L,α,β⟩ := annular_representation s t A B (j.trans o.symm)
  rw [i,h] at α
  have c := cover_extension (attach_match C D) s t tube_extension
  exact v (α.symm.trans (filling_test c u k L T (by rw [α,w,inv_inv])
    (by rw [β,j,r]) (across _ false)))

end Jones.Arborescent.Pillow.Geometry.Holonomy
