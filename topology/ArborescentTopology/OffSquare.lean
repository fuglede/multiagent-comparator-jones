import ArborescentTopology.OffSlope

/-!
# The four-punctured boundary as a pair of squares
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

open scoped Classical


abbrev Tile := I × I
def panel (i : Bool) (x : Tile) := face (i,x)

theorem panel_cont (i) : Continuous (panel i) :=
  face_continuous.comp (continuous_const.prodMk continuous_id)

theorem panel_eq {i j : Bool} {x y : Tile} :
    panel i x = panel j y ↔ x = y ∧ (i = j ∨ Geometry.Rim x.1 x.2) := by
  rw [panel,panel,face_eq,Prod.ext_iff,and_assoc]

theorem panel_embed (i) : IsEmbedding (panel i) :=
  ((panel_cont i).isClosedEmbedding (fun _ _ h => (panel_eq.mp h).1)).isEmbedding

def border := {x : Tile | Geometry.Rim x.1 x.2}
def tips := {x : Tile | (x.1 = 0 ∨ x.1 = 1) ∧ (x.2 = 0 ∨ x.2 = 1)}

theorem border_iff {x : Tile} : x ∈ border ↔
    x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1 := by
  simp [border,Geometry.Rim]

theorem tips_iff {i : Bool} {x : Tile} : panel i x ∈ corners ↔ x ∈ tips := by
  change Pillow.Path.Corner _ ↔ _
  rw [marked_iff]
  constructor
  · rintro ⟨⟨j,k⟩,h⟩
    change panel false (bit j,bit k) = panel i x at h
    rw [← (panel_eq.mp h).1]
    cases j <;> cases k <;> simp [tips,bit]
  rintro ⟨a,b⟩
  obtain ⟨j,u⟩ : ∃ j, bit j = x.1 := by
    rcases a with t|t
    · exact ⟨false,t.symm⟩
    exact ⟨true,t.symm⟩
  obtain ⟨k,v⟩ : ∃ k, bit k = x.2 := by
    rcases b with t|t
    · exact ⟨false,t.symm⟩
    exact ⟨true,t.symm⟩
  refine ⟨(j,k),?_⟩
  change panel false (bit j,bit k) = panel i x
  rw [u,v]
  exact panel_eq.mpr ⟨rfl,.inr (border_iff.mpr
    (a.imp_right Or.inl))⟩

theorem corners_closed : IsClosed corners := by
  have v : corners = Set.range mark := Set.ext marked_iff
  rw [v]
  exact (Set.finite_range _).isClosed

theorem border_compact : CompactSpace border := by
  have e : border = {x | panel false x = panel true x} := by
    ext x
    simp [border,panel_eq]
  rw [e]
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq (panel_cont _) (panel_cont _)).isCompact

theorem panel_joint :
    Joint (Subtype.val : border → Tile) Subtype.val (panel false) (panel true) := by
  refine ⟨panel_embed _,panel_embed _,fun x y => ?_⟩
  rw [panel_eq]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨⟨_,h.resolve_left (by decide)⟩,rfl,rfl⟩
  rintro ⟨z,rfl,rfl⟩
  exact ⟨rfl,.inr z.prop⟩

theorem panel_spans : Spans (panel false) (panel true) := by
  intro p
  obtain ⟨⟨i,x⟩,rfl⟩ := face_onto p
  cases i
  · exact .inl ⟨x,rfl⟩
  exact .inr ⟨x,rfl⟩

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
