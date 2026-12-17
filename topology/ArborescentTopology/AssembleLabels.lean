import ArborescentTopology.TileLabels

/-!
# Assembling strand labelings in disjoint interiors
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

def Keeps (V S : Set Ball) := ∀ x ∈ V, x ∈ Ball.edge → x ∈ S

def Outside (a : Ball → Ball) := ∀ x, a x ∈ Ball.edge → x ∈ Ball.edge

def Faces (a b : Ball → X) := ∀ x y, a x = b y → x ∈ Ball.edge ∧ y ∈ Ball.edge

omit [TopologicalSpace X] in
theorem Faces.overlap {a b : Ball → X} {P Q : Set Ball} (h : Faces a b)
    (u : Keeps V P) (v : Keeps W Q) : (a '' V) ∩ (b '' W) ⊆ a '' P ∩ b '' Q := by
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
  have t := h x y e.symm
  exact ⟨⟨x,u _ hx t.1,rfl⟩,⟨y,v _ hy t.2,e⟩⟩

theorem Keeps.image {P : Set Ball} {a : Ball → Ball} (h : Keeps V P) (t : Outside a) :
    Keeps (a '' V) (a '' P) := by
  rintro _ ⟨x,u,rfl⟩ k
  exact mem_image_of_mem _ (h _ u (t x k))

theorem Keeps.union {P Q : Set Ball} (h : Keeps V P) (t : Keeps W Q) :
    Keeps (V ∪ W) (P ∪ Q) := fun x h' k => h'.imp (fun u => h x u k) (fun u => t x u k)

theorem Keeps.mono {P Q : Set Ball} (h : Keeps V P) (t : P ⊆ Q) : Keeps V Q :=
  fun x m k => t (h x m k)

theorem Outside.fixed {a : Ball ≃ₜ Ball} (h : Fixed a) : Outside a := by
  intro x t
  obtain ⟨p,k⟩ := (mem_edge _).mp t
  exact (mem_edge _).mpr ⟨p,a.injective ((h _).trans k)⟩

theorem Outside.cone (g : Boundary ≃ₜ Boundary) : Outside (coneMap g) := by
  intro x t
  obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
  rw [coneMap_pt] at t
  exact (level_pt ..).trans ((level_pt ..).symm.trans t)

theorem Outside.lifted (g k) : Outside (Screen.lift g k) := by
  intro x t
  obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
  change Ball.act _ (pt r p) ∈ Ball.edge at t
  rw [act_pt] at t
  exact (level_pt ..).trans ((level_pt ..).symm.trans t)

theorem Outside.put (i : Bool) : Outside (Screen.put i) := by
  intro x t
  have k := Outside.fixed switch_fixed _ t
  exact Outside.fixed (inner_fixed i) _ ((mem_edge _).mpr
    (embed_boundary i _ ((mem_edge _).mp k)))

theorem put_faces : Faces (Screen.put false) (Screen.put true) := by
  intro x y e
  obtain ⟨d,a,b⟩ := (embed_meet _ _).mp (switch.injective e)
  exact ⟨Outside.fixed (inner_fixed false) _ ((mem_edge _).mpr ⟨_,a.symm⟩),
    Outside.fixed (inner_fixed true) _ ((mem_edge _).mpr ⟨_,b.symm⟩)⟩

theorem put_embedding (i) : IsEmbedding (Screen.put i) :=
  ((put_continuous i).isClosedEmbedding (put_injective i)).isEmbedding

theorem Faces.compatible {a b : Ball → X} {D : Strands α V} {E : Strands β W}
    (h : Faces a b) (p : IsEmbedding a) (q : IsEmbedding b) (u : Keeps V D.cut) (v : Keeps W E.cut) :
    a '' V ∩ b '' W ⊆ (D.push p).cut ∩ (E.push q).cut := by
  rw [Strands.cut_push,Strands.cut_push]
  exact h.overlap u v

/-- A common set of observed points determines the labels on the cut
strands and on the smoothed set. It includes all points on the ball's boundary. -/
structure Agreement (D : Strands α V) (s : α → Bool) (R S : Set Ball) : Prop where
  same : Rule.Same (D.rule s) (Rule.plain R) S
  base : Keeps V S
  resolved : Keeps R S

variable {D : Strands α V} {E : Strands β W} {s : α → Bool} {t : β → Bool}
    {R P Q L : Set Ball}

theorem Agreement.kept (h : Agreement D s R P) : Keeps V D.cut := h.base.mono h.same.left

theorem Agreement.push {a : Ball → Ball} (h : Agreement D s R P)
    (p : IsEmbedding a) (k : Outside a) :
    Agreement (D.push p) s (a '' R) (a '' P) := by
  refine ⟨?_,h.base.image k,h.resolved.image k⟩
  rw [Strands.rule_push,← Rule.plain_push p]
  exact h.same.push p.injective

theorem Agreement.join [T2Space X] {a b : Ball → X} (h : Agreement D s R P)
    (j : Agreement E t L Q) (p : IsEmbedding a) (q : IsEmbedding b)
    (f : Faces a b) (u : IsCompact V) (w : IsCompact W) (r : IsCompact R) (l : IsCompact L) :
    Rule.Same (((D.push p).join (E.push q) (f.compatible p q h.kept j.kept)).rule (Sum.elim s t))
      (Rule.plain (a '' R ∪ b '' L)) (a '' P ∪ b '' Q) := by
  rw [Strands.rule_join _ _ _ (u.image p.continuous).isClosed (w.image q.continuous).isClosed,
    Strands.rule_push,Strands.rule_push,
    ← Rule.plain_joint (r.image p.continuous).isClosed (l.image q.continuous).isClosed,
    ← Rule.plain_push p,← Rule.plain_push q]
  exact (h.same.push p.injective).joint (j.same.push q.injective)
    ((inter_subset_inter (image_mono D.sub) (image_mono E.sub)).trans
      (f.overlap h.base j.base)) (f.overlap h.resolved j.resolved)

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
