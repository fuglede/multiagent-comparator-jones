import ArborescentTopology.OffLarge

/-!
# The exterior two edge words act in every reduction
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

open Patch

def bottomMid : Tile := (half,0)
def sideMid (i : Bool) : Tile := (bit i,half)

theorem bottom_ok : bottomMid ∉ tips ∧ panel false bottomMid = panel true bottomMid := by
  refine ⟨?_,panel_eq.mpr ⟨rfl,.inr (border_iff.mpr (.inr (.inr (.inl rfl))))⟩⟩
  rintro ⟨p,_⟩
  exact p.elim mid.1.ne' mid.2.ne

theorem side_ok (i) : sideMid i ∉ tips ∧ panel false (sideMid i) = panel true (sideMid i) := by
  refine ⟨?_,panel_eq.mpr ⟨rfl,.inr (border_iff.mpr ?_)⟩⟩
  · rintro ⟨_,p⟩
    exact p.elim mid.1.ne' mid.2.ne
  cases i
  · exact .inl rfl
  exact .inr (.inl rfl)

variable {D : Type} [Group D] {l r t : D} {a : Cochain Boundary D}
    {φ : D →* G} {H : Subgroup G} {f : Boundary → G}

theorem reduction_edge (w : (frame l r t).Yields a) (h : Reduce corners a φ H f) (i) :
    (frame l r t).side i ∈ base φ H (f (panel false bottomMid)) := by
  have v (j) := h.restrict (panel_cont j) (B := tips) (fun _ k => mt tips_iff.mp k)
  have p := (v false).along panel_connected (w false) (side_ok i).1 bottom_ok.1
  have q := (v true).along panel_connected (w true) bottom_ok.1 (side_ok i).1
  have e : (frame l r t).read true bottomMid = 1 := by
    simp [frame,Edges.read,Edges.jump,bottomMid,mid.1.ne',mid.2.ne]
  have d : (frame l r t).read true (sideMid i) = (frame l r t).side i := by
    cases i <;> simp [Edges.read,Edges.jump,sideMid,bit,Edges.side]
  have z := H.mul_mem p q
  rw [base_mem]
  simpa only [e,d,show (frame l r t).read false = fun _ => 1 from rfl,inv_one,mul_one,
    map_one,one_mul,Function.comp_apply,← bottom_ok.2,← (side_ok i).2,mul_assoc,
    mul_inv_cancel_left] using z

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
