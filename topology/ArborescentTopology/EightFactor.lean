import ArborescentTopology.OffMeridians

/-!
# The unrestricted crossing minimum is ten for either sign of the extremal factor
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

namespace Eight


open Direct Extremal

variable {K : Set RoundThree}

theorem realizes_rich (h : Realizes (frame l r t) K) (j : AdmissibleCover K) :
    Rich K rot := by
  obtain ⟨c,f,u,d,k,v⟩ := h
  have b := complement_connected j
  refine ⟨b.nonempty,c,u,?_⟩
  intro G _ φ H g m y w
  have q := m.restrict d (B := corners) (fun _ z => mt (k _).mp z)
  have z : f (panel false bottomMid) ∉ K := mt (k _).mp (mt tips_iff.mp bottom_ok.1)
  exact m.large b.2 z w (large (reduction_edge v q false) (reduction_edge v q true))

theorem positive : Rich (Three.round '' Signed 1) rot := by
  have a : Factor (Three.round '' Signed 1) := ⟨1,.inl rfl,ambient_refl _⟩
  exact realizes_rich transport (BallFactors.single a).admissible

theorem factor (a : Factor K) : Rich K rot := by
  obtain ⟨e,u,f⟩ := a
  rcases u with h|h
  · rw [h] at f
    exact positive.ambient f.symm
  rw [h] at f
  exact ((positive.transport oppositeSphere).ambient (reverse_signed 1)).ambient f.symm

theorem projection_lower (a : Factor K) {c : ℕ} (p : HasProjection K c) :
    10 ≤ c := by
  obtain ⟨P,_⟩ := (ten_tiles a).2.2
  have k := ((BallFactors.single a).counts P).affine_lower (by decide)
    (factor a).represents p
  rw [rank] at k
  omega

theorem ten (a : Factor K) : crossings K = 10 := by
  obtain ⟨_,u,P,_⟩ := ten_tiles a
  exact Nat.le_antisymm u.bound (projection_lower a (minimum P).1)

end Eight

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
