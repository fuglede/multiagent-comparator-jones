import ArborescentTopology.FibredRegion

/-!
# Cylindrical products and gluings isotopic to affine maps
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
variable {i : Torus → X} {k : Torus → W}
variable [CompactSpace X] [T2Space X]

theorem Tree.change_affine (h : Tree i) (H : Isotopy Torus)
    (g : M.Marking) (t : g.linearPart.det = 1) (v : Torus)
    (a : ∀ z, H.atTime 0 z = lift g z + v) : Tree (i ∘ H.atTime 1) := by
  apply h.change H
  rw [show ⇑(H.atTime 0) = fun z => lift g z + v from funext a]
  exact h.affine g t v

variable [T2Space W] {f : X → W} {v : Band → W}

theorem Tree.cylinder (h : Tree i) (j : Joint i base f v)
    (s : Spans f v) (a : ∀ t, v (atWall t) = k t) : Tree k := by
  obtain ⟨F⟩ := h.covered.collar
  obtain ⟨_,_,u⟩ := detach F
  obtain ⟨e,_,w⟩ := u.joint.equivalence j u.span s
  refine .copy e ?_ h
  intro t
  rw [← u.end_eq,w,a]

theorem cylinder_detects (j : Joint i base f v)
    (s : Spans f v) (a : ∀ t, v (atWall t) = k t) (u : Detects k) : Detects i := by
  apply j.inherit s (j.embedding base_embedding) base_embedding u atWall_embedding.continuous
  exact a

/-- A chart isotopic to an affine chart. The translation is unrestricted. -/
def AffineClass (ε : ℤ) (e : Torus ≃ₜ Torus) :=
  ∃ (H : Isotopy Torus) (g : M.Marking) (v : Torus),
    g.linearPart.det = ε ∧ (∀ t, H.atTime 0 t = lift g t + v) ∧ H.atTime 1 = e

theorem affine_class {ε : ℤ} {e : Torus ≃ₜ Torus} {g : M.Marking} (v : Torus)
    (d : g.linearPart.det = ε) (h : ∀ t, e t = lift g t + v) : AffineClass ε e :=
  ⟨Isotopy.constant e,g,v,d,h,rfl⟩

theorem Tree.change_class (a : Tree i) {e : Torus ≃ₜ Torus} (h : AffineClass 1 e) :
    Tree (i ∘ e) := by
  obtain ⟨H,g,w,t,b,rfl⟩ := h
  exact a.change_affine H g t w b

end Jones.Arborescent.Pillow.Geometry.Graph
