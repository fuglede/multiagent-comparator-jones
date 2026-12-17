import ArborescentTopology.OffJoin

/-!
# Recovering the prescribed four edge transitions in a closed link complement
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


open Direct (hemisphere_span)

theorem split_joint : Joint (pt 1) (pt 1) (hemi false) (hemi true) := by
  refine ⟨hemi_embed _,hemi_embed _,?_⟩
  intro x y
  rw [hemi_eq]
  constructor
  · rintro ⟨rfl,u⟩
    obtain ⟨p,rfl⟩ := u.resolve_left (by decide)
    exact ⟨p,rfl,rfl⟩
  rintro ⟨p,rfl,rfl⟩
  exact ⟨rfl,.inr ⟨p,rfl⟩⟩

theorem split_spans : Spans (hemi false) (hemi true) :=
  hemisphere_span (Homeomorph.refl _)

def Realizes (E : Edges G) (K : Set RoundThree) :=
  ∃ (c : Cochain RoundThree G) (f : Boundary → RoundThree),
    Away K c ∧ Continuous f ∧ (∀ p, f p ∈ K ↔ p ∈ corners) ∧ E.Yields (pull c f)

theorem Filled.close (l : Filled A E a) (r : Filled B E b) : Realizes E (Direct.halves A B) := by
  have t (p) : pt 1 p ∈ A ↔ pt 1 p ∈ B := (l.ends p).trans (r.ends p).symm
  have e : pt 1 ⁻¹' B = corners := Set.ext r.ends
  have u := l.labels.unique r.labels
  rw [← e] at u
  obtain ⟨c,w,m,_⟩ := sew_pair split_joint split_spans edge_embedding.continuous
    edge_embedding.continuous edge_embedding.injective l.closed r.closed t l.away r.away u
  refine ⟨c,hemi false ∘ pt 1,w,(hemi_embed _).continuous.comp edge_embedding.continuous,?_,
    l.labels.of_match (m.restrict edge_embedding.continuous fun _ j => mt (l.ends _).mp j)⟩
  exact fun p => (Set.ext_iff.mp (sides_away split_joint t).1 _).trans (l.ends p)

theorem triple {C : Set Ball} {d : Cochain Ball G} (l : Filled A E a)
    (r : Filled B F b) (t : Filled C (E.joined F) d)
    (g : E.r = F.l) (k : E.b = F.b) (u : E.t = F.t) :
    Realizes (E.joined F) (Direct.halves (SumBall.join A B) C) := by
  obtain ⟨_,v,_⟩ := l.join r g k u
  exact v.close t

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
