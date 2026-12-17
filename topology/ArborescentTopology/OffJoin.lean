import ArborescentTopology.OffFilling

/-!
# Composing tangle representations by horizontal sum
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

attribute [local irreducible] Ball.pt


open Comparison (edge_embedding hemi hemi_eq hemi_embed)
variable {A B : Set Ball} {E F : Edges G} {a b : Cochain Ball G} {i : Bool}


omit [Group G] in
theorem match_disks {a b : Cochain Boundary G}
    (h : ∀ i, Match (disk i ⁻¹' corners) (pull a (disk i)) (pull b (disk i))) :
    Match corners a b := by
  intro p k
  have t (i) (d) (e : disk i d = p) :
      ∀ᶠ q in 𝓝 d, a p (disk i q) = b p (disk i q) := by
    subst p
    exact h i d k
  have f (i) := nearby (disk_continuous i).isClosedMap (t i)
  filter_upwards [f false,f true] with q d r
  obtain ⟨i,x,rfl⟩ := disk_onto q
  cases i
  · exact d x rfl
  exact r x rfl

theorem Filled.outer_match (H : Edges G) {v : Cochain Boundary G} {c : Cochain Ball G}
    (h : H.Yields v) (l : Filled A E a) (m : Match A a (pull c (embed i)))
    (e : H.side i = E.side i) (k : H.b = E.b) (u : H.t = E.t) :
    Match (disk i ⁻¹' corners) (pull v (disk i)) (pull (pull c (pt 1)) (disk i)) := by
  have v₁ := h.disk_match l.labels e k u
  have v₂ := m.restrict (rim_embed i).continuous (U := disk i ⁻¹' corners)
    (fun d j => mt (l.ends _).mp j)
  change Match _ _ (pull c (embed i ∘ rimDisk i)) at v₂
  rw [show embed i ∘ rimDisk i = rimDisk i from funext (embed_outer i)] at v₂
  exact v₁.trans v₂

def Edges.joined (E F : Edges G) : Edges G := ⟨E.l,F.r,E.b,E.t⟩

theorem Filled.join (l : Filled A E a) (r : Filled B F b)
    (g : E.r = F.l) (k : E.b = F.b) (u : E.t = F.t) :
    ∃ c, Filled (SumBall.join A B) (E.joined F) c ∧
      Match A a (pull c (embed false)) ∧ Match B b (pull c (embed true)) := by
  obtain ⟨c,w,m,n⟩ := sew_pair join_joint join_spans (rim_embed _).continuous
    (rim_embed _).continuous (rim_embed _).injective l.closed r.closed
    (l.meet r) l.away r.away (l.seam r g k u)
  refine ⟨c,⟨((embed_embedding false).continuous.isClosedMap _ l.closed).union
    ((embed_embedding true).continuous.isClosedMap _ r.closed),?_,w,?_⟩,m,n⟩
  · intro p
    obtain ⟨i,d,rfl⟩ := disk_onto p
    obtain ⟨f,t⟩ := sides_away join_joint (l.meet r)
    rw [← embed_outer i]
    cases i
    · exact (Set.ext_iff.mp f _).trans (l.ends _)
    exact (Set.ext_iff.mp t _).trans (r.ends _)
  obtain ⟨v,_,h⟩ := (E.joined F).exists_transport
  apply h.of_match
  apply match_disks
  intro i
  cases i
  · exact Filled.outer_match _ h l m rfl rfl rfl
  exact Filled.outer_match _ h r n rfl k u

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
