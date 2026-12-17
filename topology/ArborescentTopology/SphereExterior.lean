import ArborescentTopology.DirectFilling
import ArborescentTopology.PortUnion

/-!
# Identifying each exterior with the outside of an embedded solid torus in the round sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch Examples Graph

variable {X : Type} [TopologicalSpace X] {i : Torus → X} {g : Torus ≃ₜ Torus}

/-- A realization by a knot exterior in the round three-sphere.
The boundary parameter `t` of the exterior meets `g t` of the solid torus. -/
structure Realization (i : Torus → X) (g : Torus ≃ₜ Torus) where
  outside : X → RoundThree
  tube : Solid → RoundThree
  joint : Joint i (wall ∘ g) outside tube
  covers : Spans outside tube

namespace Realization

variable (E : Realization i g)

def knot := Set.range (E.tube ∘ core)

theorem circle : IsCircle E.knot :=
  ⟨(E.joint.right.comp core_embedding).toHomeomorph⟩

theorem on_wall (t : Torus) : E.outside (i t) = E.tube (wall (g t)) :=
  E.joint.touch t

theorem meets (z : Solid) : E.tube z ∈ Set.range E.outside ↔ z ∈ Set.range wall := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨a,_,rfl⟩ := (E.joint.meet _ _).mp h
    exact ⟨_,rfl⟩
  rintro ⟨t,rfl⟩
  obtain ⟨u,rfl⟩ := g.surjective t
  exact ⟨_,E.on_wall u⟩

theorem complement : (Set.range E.outside)ᶜ = E.tube '' (Set.range wall)ᶜ := by
  ext p
  constructor
  · intro j
    rcases E.covers p with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (j ⟨x,rfl⟩).elim
    exact ⟨_,fun u => j ((E.meets y).mpr u),rfl⟩
  rintro ⟨y,h,rfl⟩ t
  exact h ((E.meets y).mp t)

theorem neighborhood [CompactSpace X] :
    IsOpen (E.tube '' (Set.range wall)ᶜ) ∧ E.knot ⊆ E.tube '' (Set.range wall)ᶜ := by
  refine ⟨?_,?_⟩
  · rw [← E.complement]
    exact (isCompact_range E.joint.left.continuous).isClosed.isOpen_compl
  rintro _ ⟨a,rfl⟩
  exact ⟨_,core_inside a,rfl⟩

theorem exterior : Nonempty (X ≃ₜ ↥((E.tube '' (Set.range wall)ᶜ)ᶜ)) := by
  rw [← E.complement,compl_compl]
  exact ⟨E.joint.left.toHomeomorph⟩

end Realization

variable {A : Set Ball} {v : V} [CompactSpace X] [T2Space X]

theorem realize_filling {C : TangleCover X A} {B : Cap v} {u : Torus ≃ₜ Torus}
    (j : B.cover.port = wall ∘ u) (f : (filled C B).Space ≃ₜ RoundThree) :
    Nonempty (Realization C.port (seam.trans u)) := by
  let P := filled C B
  refine ⟨⟨f ∘ P.left,f ∘ P.right,⟨f.isEmbedding.comp P.left_embedding,
    f.isEmbedding.comp P.right_embedding,?_⟩,?_⟩⟩
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,f.injective.eq_iff,P.meet]
    change (∃ t, x = C.port t ∧ y = B.cover.port (seam t)) ↔ _
    rw [j]
    rfl
  intro z
  obtain ⟨w,rfl⟩ := f.surjective z
  rcases P.sides w with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

def verticalChart := seam.trans (rechart verticalMark (by decide)).symm
def horizontalChart := seam.trans (rechart horizontalMark (by decide)).symm

theorem vertical_chart (u : ℝ) (a : Angle) :
    verticalChart (phase u,a) = (a,phase (u-1)) := by
  obtain ⟨w,rfl⟩ := phase_quotient.surjective a
  change lift (undoMark verticalMark) (lift Geometry.reflection (phase u,phase w)) = _
  rw [lift_reflection]
  change lift _ (wrap (1-u,w)) = wrap (w,u-1)
  rw [lift_wrap]
  apply congrArg wrap
  simp [undoMark,verticalMark,M.inv,M.act,V.sign,affine,shift,linear]

theorem horizontal_chart (u : ℝ) (a : Angle) :
    horizontalChart (phase u,a) = (phase (1-u),a) := by
  obtain ⟨w,rfl⟩ := phase_quotient.surjective a
  change lift (undoMark horizontalMark) (lift Geometry.reflection (phase u,phase w)) = _
  rw [lift_reflection]
  exact lift_id _

theorem vertical_exterior {x : Expr} {n : ℤ} (h : Good x n) :
    Nonempty (Realization (piece x).cover.port verticalChart) := by
  obtain ⟨_,u,_,⟨f⟩⟩ := vertical_fill h
  exact realize_filling u f

theorem horizontal_exterior :
    Nonempty (Realization (piece partner).cover.port horizontalChart) := by
  obtain ⟨_,u,_,⟨f⟩⟩ := horizontal_fill
  exact realize_filling u f

end Jones.Arborescent.Pillow.Geometry.Direct
