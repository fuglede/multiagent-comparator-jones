import ArborescentTopology.PortIsotopy

/-!
# Allowing arbitrary torus translations in every gluing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

def translation (v : Torus) : Isotopy Torus :=
  let γ := PathConnectedSpace.somePath (0:Torus) v
  { atTime := fun s => Homeomorph.addRight (γ s)
    forward := continuous_snd.add (γ.continuous.comp continuous_fst)
    backward := continuous_snd.add (γ.continuous.comp continuous_fst).neg }

theorem translation_start (v x) : (translation v).atTime 0 x = x := by
  change x + PathConnectedSpace.somePath (0:Torus) v 0 = x
  simp

theorem translation_end (v x) : (translation v).atTime 1 x = x + v := by
  change x + PathConnectedSpace.somePath (0:Torus) v 1 = _
  simp

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
variable {i : Torus → X} {j : Torus → Y}

theorem Tree.translate (h : Tree i) (v : Torus) :
    Tree (fun x => i (x+v)) := by
  have t : Tree (i ∘ (translation v).atTime 0) := by
    rw [show i ∘ (translation v).atTime 0 = i from funext fun x => congrArg i
      (translation_start v x)]
    exact h
  have a := h.change _ t
  rwa [show i ∘ (translation v).atTime 1 = fun x => i (x+v) from funext fun x =>
    congrArg i (translation_end v x)] at a

theorem Tree.affine (h : Tree i) (g : M.Marking) (t : g.linearPart.det = 1) (v : Torus) :
    Tree (fun x => i (lift g x + v)) :=
  (h.translate v).mark g t

theorem affine_glue (d : Tree i) (u : Tree j) (g : M.Marking) (t : g.linearPart.det = -1)
    (v : Torus) {f : X → W} {q : Y → W} (s : Joint i (fun x => j (lift g x + v)) f q)
    (w : Spans f q) : ClosedTree W :=
  .glue d (u.translate v) g t s w

/-- An isotopy to an affine map with unrestricted translational part suffices. -/
theorem affine_isotopy (d : Tree i) (u : Tree j) (H : Isotopy Torus) (g : M.Marking)
    (t : g.linearPart.det = -1) (v : Torus) (a : ∀ z, H.atTime 0 z = lift g z + v)
    {f : X → W} {q : Y → W} (s : Joint i (j ∘ H.atTime 1) f q) (w : Spans f q) :
    ClosedTree W := by
  let R := (Isotopy.constant (Homeomorph.addRight (-v))).compose H
  have r : ∀ z, R.atTime 0 z = lift g z := by
    intro z
    change H.atTime 0 z + -v = _
    rw [a,add_assoc,add_neg_cancel,add_zero]
  have y : j ∘ H.atTime 1 = (fun x => j (x+v)) ∘ R.atTime 1 := by
    funext z
    change j (H.atTime 1 z) = j (H.atTime 1 z + -v + v)
    rw [add_assoc,neg_add_cancel,add_zero]
  rw [y] at s
  exact glue_isotopic d (u.translate v) R g t r s w

end Jones.Arborescent.Pillow.Geometry.Graph
