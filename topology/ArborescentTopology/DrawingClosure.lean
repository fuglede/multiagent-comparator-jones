import ArborescentTopology.DrawingSums

/-!
# Spherical closure of the weighted drawings and their smoothings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open Diagram

variable {i j : Bool} {V W Z : Set Ball} {d e : Diagram}

attribute [local irreducible] Ball.pt wedge slice SumBall.embed Three.round

def rear := showAt true ∘ (coneMap reflect)

theorem front_embedding (b) : IsEmbedding (showAt b) :=
  ((showAt_continuous b).isClosedEmbedding (showAt_injective b)).isEmbedding

theorem rear_embedding : IsEmbedding rear :=
  (front_embedding true).comp (coneMap reflect).isEmbedding

theorem opposite : Faces (showAt false) rear := by
  intro x y e
  have t := hem_eq.mp (Three.round.injective e)
  have j := (mem_edge _).mpr (t.2.resolve_left Bool.false_ne_true)
  exact ⟨Outside.fixed frame_fixed _ j,
    Outside.cone _ _ (Outside.fixed frame_fixed _ (t.1 ▸ j))⟩

def screenClose (V W : Set Ball) := showAt false '' V ∪ rear '' W

theorem projected_closure (a : Relative d.realize V) (b : Relative e.realize W) :
    Ambient (d.close e) (screenClose V W) := by
  have h := link_relative (A := V) (B := coneMap reflect '' W)
    (Relative.of_fixed _ frame_fixed rfl) (Relative.of_fixed _ frame_fixed rfl)
  apply ((numerator_relative a b).transport Three.round).trans
  have u := h.transport Three.round
  simp only [screenClose,rear,numerator,link,Set.image_union,Set.image_image,Set.image_comp] at u ⊢
  exact u

variable [Fintype α] [Fintype β]

namespace Drawing

variable (B : Drawing d α) (C : Drawing e β)

def closed := screenClose B.shape C.shape

theorem realize : Ambient (d.close e) (B.closed C) :=
  projected_closure B.relative C.relative

theorem projection : Projection (B.closed C) (d.count + e.count) := by
  unfold closed screenClose rear
  rw [Set.image_comp]
  exact (face_projection B.regular false).union (face_projection C.regular.reflect_input true)
    (clean_close B.regular C.regular.reflect_input)

def strands : Strands (α ⊕ β) (B.closed C) :=
  (B.paths.push (front_embedding false)).join (C.paths.push rear_embedding)
    (opposite.compatible _ _ B.edges C.edges)

theorem crosses_view : (B.strands C).crosses view := by
  refine Strands.together _ (Strands.project _ B.crosses ?_) (Strands.project _ C.crosses ?_)
  · intro x l y r h
    rw [showAt_view false (B.regular.thin _ l),showAt_view false (B.regular.thin _ r),h]
  intro x l y r h
  have a := C.regular.reflect_input
  have k := a.thin _ (mem_image_of_mem (coneMap reflect) l)
  have z := a.thin _ (mem_image_of_mem (coneMap reflect) r)
  rw [rear,Function.comp_apply,Function.comp_apply,showAt_view true k,showAt_view true z,
    (mirror_view ..).1,(mirror_view ..).1,h]

theorem labels (s : d.State) (t : e.State) :
    Nat.card (((B.strands C).rule (B.combine C (s,t))).Paint) =
      2^Resolution.count (d.smoothing e s t) := by
  obtain ⟨R,P,r,a⟩ := B.resolves s
  obtain ⟨L,Q,l,b⟩ := C.resolves t
  have u := a.join b (front_embedding false) rear_embedding opposite B.compact C.compact
    (compact_image r) (compact_image l)
  have m : Resolution.Partition (d.smoothing e s t) (Resolution.count (d.smoothing e s t)) := by
    rw [(smoothing_components d e s t).2]
    exact ((d.smooth s).close (e.smooth t)).image Three.round.continuous Three.round.injective
  exact u.card.trans (Rule.count (m.motion (projected_closure r l)))

variable {D : Crossings (B.closed C) (d.count + e.count)} {u : Angle ≃ₜ B.closed C}

theorem count (R : Reading (B.strands C) D u) (k : 0 < d.count + e.count)
    {π : Equiv.Perm (Visit (d.count+e.count))} (p : Next (D.index u) π)
    (s : d.State) (t : e.State) :
    loops π (R.convert (B.combine C (s,t))) = Resolution.count (d.smoothing e s t) := by
  have j := (R.count k p (B.combine C (s,t))).symm.trans (B.labels C s t)
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) j

end Drawing

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
