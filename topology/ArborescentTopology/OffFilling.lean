import ArborescentTopology.OffPair

/-!
# Boundary data of two tangle complements to be joined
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


structure Filled (A : Set Ball) (E : Edges G) (a : Cochain Ball G) : Prop where
  closed : IsClosed A
  ends : ∀ p, pt 1 p ∈ A ↔ p ∈ corners
  away : Away A a
  labels : E.Yields (pull a (pt 1))

theorem Edges.Rows.fill {q p : ℤ} (T : E.Rows q p) (h : 0 < q)
    (u : V.UnitVal p) (k : IsClosed (slope ⟨q,p⟩)) :
    ∃ c, Filled (slope ⟨q,p⟩) E c := by
  obtain ⟨d,w,y⟩ := E.exists_transport
  obtain ⟨c,f,g⟩ := T.over h u y w k
  exact ⟨c,k,slope_boundary _,f,y.of_match g⟩

def rimDisk (i : Bool) := pt 1 ∘ disk i

theorem rim_embed (i : Bool) : IsEmbedding (rimDisk i) :=
  edge_embedding.comp ((disk_continuous i).isClosedEmbedding
    (fun _ _ h => (disk_eq.mp h).1)).isEmbedding

theorem join_joint : Joint (rimDisk true) (rimDisk false) (embed false) (embed true) :=
  ⟨embed_embedding _,embed_embedding _,embed_meet⟩

theorem join_spans : Spans (embed false) (embed true) := by
  intro x
  obtain ⟨i,y,h⟩ := embed_onto x
  cases i
  · exact .inl ⟨_,h⟩
  exact .inr ⟨_,h⟩

theorem disk_corners (d : Diamond) : disk true d ∈ corners ↔ disk false d ∈ corners := by
  have t (i : Bool) : disk i d ∈ corners ↔ ∃ b, endpoint b = d := by
    change Pillow.Path.Corner _ ↔ _
    rw [marked_iff]
    constructor
    · rintro ⟨⟨j,b⟩,v⟩
      exact ⟨b,(disk_eq.mp ((disk_mark _ _).trans v)).1⟩
    rintro ⟨b,rfl⟩
    exact ⟨(i,b),(disk_mark _ _).symm⟩
  rw [t,t]

theorem Filled.meet (l : Filled A E a) (r : Filled B F b) (d : Diamond) :
    rimDisk true d ∈ A ↔ rimDisk false d ∈ B := by
  rw [rimDisk,rimDisk,Function.comp_apply,Function.comp_apply,l.ends,r.ends,disk_corners]

theorem Filled.seam (l : Filled A E a) (r : Filled B F b)
    (g : E.r = F.l) (k : E.b = F.b) (u : E.t = F.t) :
    Match (rimDisk false ⁻¹' B) (pull a (rimDisk true)) (pull b (rimDisk false)) := by
  have t := l.labels.reverse.disk_match (i := false) r.labels g k u
  have v : reflect ∘ disk false = disk true := funext (reflect_disk false)
  change Match _ (pull a (pt 1 ∘ reflect ∘ disk false)) _ at t
  rw [v] at t
  have m : rimDisk false ⁻¹' B = disk false ⁻¹' corners :=
    Set.ext fun d => r.ends _
  rw [m]
  exact t

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
