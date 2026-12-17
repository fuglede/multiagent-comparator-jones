import ArborescentTopology.CapAlign

/-!
# Matching transport on the punctured sphere after removing each cap
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]

open Comparison
open Direct (halves polarBlock polar_axis polar_skin)
attribute [local instance] radius_connected
attribute [local irreducible] Ball.pt hem polarBlock


variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

variable {a : Cochain Ball (Motion T)} {F : Lift → Motion T} {g : Motion T}
    {A : Set Ball} {d : Cochain RoundThree (Motion T)}

variable {R : Type} [AddCommGroup R] [Module ℚ R] {U : R ≃ₗ[ℚ] R} {B : Set Ball}

structure Aligned (A : Set Ball) (T : E ≃ₗ[ℚ] E) (k : Cochain Boundary ℤ) where
  free : NoFixed T
  closed : IsClosed A
  ends : StandardNear A poles
  c : Cochain Ball (Motion T)
  away : Away A c
  spans : Spanning A c
  boundary : Match poles (pull c (pt 1)) (purePower T k)

theorem Based.opened [FiniteDimensional ℚ R] (P : Based A T) (Q : Based B U)
    (j : StandardNear B poles) (h : IsClosed B) :
    Nonempty (Aligned B U (pull P.index (pt 1))) := by
  obtain ⟨v,m⟩ := P.align Q
  have t := Q.away.restrict (hemi_embed false).continuous (U := B)
    fun x u => mt (left_piece j radial_edge x).mp u
  refine ⟨⟨Q.free,h,j,adjust v (pull Q.c (hemi false)),t.adjust v,
    Spanning.adjust (Spanning.uncap Q.spans Q.away j) v,?_⟩⟩
  have a := m.restrict edge_embedding.continuous (U := poles)
    fun _ e => mt (at_ends radial_edge _).mp e
  intro x r
  filter_upwards [a x r] with y w
  simp only [pull,adjust,hemi_wall,purePower] at w ⊢
  exact w

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
