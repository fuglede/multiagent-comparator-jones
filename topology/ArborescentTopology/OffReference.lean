import ArborescentTopology.OffParallel

/-!
# The exponent representation of the unknot, including empty summands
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

theorem left_right {x : Tile} (h : x.1 = 0 ∨ x.1 = 1) :
    panel true x ∈ lines ⟨0,1⟩ := by
  rw [vertical_lines]
  obtain ⟨i,u⟩ : ∃ i, bit i = x.1 := by
    rcases h with t|t
    · exact ⟨false,t.symm⟩
    exact ⟨true,t.symm⟩
  refine ⟨i,x.2,?_⟩
  change panel false (bit i,x.2) = panel true x
  rw [u]
  exact panel_eq.mpr ⟨rfl,.inr (border_iff.mpr (h.imp_right Or.inl))⟩

theorem bottom_top {x : Tile} (h : x.2 = 0 ∨ x.2 = 1) :
    panel true x ∈ lines ⟨1,0⟩ := by
  rw [horizontal_lines]
  obtain ⟨i,u⟩ : ∃ i, bit i = x.2 := by
    rcases h with t|t
    · exact ⟨false,t.symm⟩
    exact ⟨true,t.symm⟩
  refine ⟨i,x.1,?_⟩
  change panel false (x.1,bit i) = panel true x
  rw [u]
  exact panel_eq.mpr ⟨rfl,.inr (border_iff.mpr (.inr (.inr h)))⟩

theorem reference_transport (g : G) : Realizes (frame g g 1) (Three.round '' Three.reference) := by
  have p : IsClosed (slope ⟨1,0⟩) := closed_rational .flat (by trivial) (.inl rfl)
  have q : IsClosed (slope ⟨0,1⟩) := closed_rational (.turn .flat) (by trivial) (.inr rfl)
  obtain ⟨_,u⟩ := (frame g g 1).fill_parallel p g (by
    intro x h v
    have d := mt bottom_top v
    rw [border_iff] at h
    simp only [Edges.jump,frame]
    grind)
  obtain ⟨_,w⟩ := (frame g g 1).fill_parallel q 1 (by
    intro x _ v
    have d := mt left_right v
    simp only [Edges.jump,frame]
    grind)
  rw [Three.reference,← Direct.halves_round]
  exact u.close w

abbrev Null := Fin 0 → ℚ
def neutral := LinearEquiv.refl ℚ Null

theorem neutral_rich {K : Set RoundThree} (h : Unknotted K) : Rich K neutral := by
  let l := linear neutral 1
  have v := complement_connected (Direct.BallFactors.empty round_reference).admissible
  apply Rich.ambient _ (round_reference.trans h.symm)
  obtain ⟨c,f,u,d,k,t⟩ := reference_transport l
  refine ⟨v.nonempty,c,u,?_⟩
  intro G _ φ H g m y w
  have q := m.restrict d (B := corners) (fun _ z => mt (k _).mp z)
  have z : f (panel false bottomMid) ∉ Three.round '' Three.reference :=
    mt (k _).mp (mt tips_iff.mp bottom_ok.1)
  apply m.large v.2 z w
  have b : l ∈ base φ H (g (f (panel false bottomMid))) := reduction_edge t q false
  refine ⟨⟨⟨l,b,one_ne_zero⟩,fun L _ => Submodule.eq_top_iff'.mpr ?_⟩,l,b,rfl⟩
  intro x
  rw [Subsingleton.elim x 0]
  exact L.zero_mem

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
