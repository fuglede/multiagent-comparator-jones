import ArborescentTopology.MotionPair

/-!
# Spanning affine transport on the sum of two aligned ball pairs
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
attribute [local irreducible] Ball.pt hem

variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

variable {R : Type} [AddCommGroup R] [Module ℚ R] {U : R ≃ₗ[ℚ] R}

variable {A B : Set Ball} {k : Cochain Boundary ℤ}

theorem Aligned.equal (P : Aligned A T k) (Q : Aligned B U k) :
    Match poles (pull (pushTo (includeL T U) P.c) (pt 1))
      (pull (pushTo (includeR T U) Q.c) (pt 1)) := by
  have v := P.boundary.push (includeL T U)
  have w := Q.boundary.push (includeR T U)
  exact v.trans w.symm

theorem Aligned.combine (P : Aligned A T k) (Q : Aligned B U k)
    (j : IsConnected (Direct.halves A B)ᶜ) : Rich (Direct.halves A B) (T.prodCongr U) := by
  have t (p) : pt 1 p ∈ A ↔ pt 1 p ∈ B := (at_ends P.ends p).trans (at_ends Q.ends p).symm
  have e : pt 1 ⁻¹' B = poles := Set.ext (at_ends Q.ends)
  have m := P.equal Q
  rw [← e] at m
  obtain ⟨d,w,l,r⟩ := sew_pair split_joint split_spans edge_embedding.continuous
    edge_embedding.continuous edge_embedding.injective P.closed Q.closed t
    (P.away.push _) (Q.away.push _) m
  refine ⟨j.nonempty,d,w,?_⟩
  intro G _ φ H f b x u
  have b₁ := (b.restrict (hemi_embed false).continuous (B := A)
    fun _ g => mt (left_piece P.ends Q.ends _).mp g).of_match l.symm
  have b₂ := (b.restrict (hemi_embed true).continuous (B := B)
    fun _ g => mt (right_piece P.ends Q.ends _).mp g).of_match r.symm
  let p := projectRim ⟨Comparison.start,fringe_start⟩
  have s : pt 1 p ∉ rays := by
    rw [show pt 1 p = _ from rim_coord ⟨Comparison.start,fringe_start⟩]
    exact wind_out _
  have g : p ∉ poles := mt (at_ends radial_edge _).mpr s
  have a₁ := mt (at_ends P.ends p).mp g
  have a₂ := mt (at_ends Q.ends p).mp g
  apply b.large j.2 (mt (left_piece P.ends Q.ends _).mp a₁) u
  apply Large.pair
  · exact P.spans (φ.comp (includeL T U)) H _ b₁ _ a₁
  rw [hemi_wall]
  exact Q.spans (φ.comp (includeR T U)) H _ b₂ _ a₂

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
