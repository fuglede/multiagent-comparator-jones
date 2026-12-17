import ArborescentTopology.PoleRay

/-!
# Joining a point off the link to infinity inside the complement
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

open Brown

variable {x y p : RoundThree} {D : Plan α}

def freeSpace (G : Source → Space) := (range (Brown.embedPt ∘ G))ᶜ

theorem north_free (G : Source → Space) : Brown.north ∈ freeSpace G := by
  rintro ⟨z,e⟩
  exact Brown.embed_ne _ e

theorem vertical_path {a : Space} (t : a.1 ∉ range (Prod.fst ∘ G)) :
    JoinedIn (freeSpace G) (Brown.embedPt a) Brown.north := by
  refine JoinedIn.ofLine (ray_continuous a).continuousOn (ray_zero _) (ray_one _) ?_
  rintro _ ⟨u,_,rfl⟩
  by_cases e : u = 1
  · rw [e,ray_one]
    exact north_free G
  have g : rayPath a u = Brown.embedPt (abovePoint a u) := Subtype.ext (ray_embed _ e)
  rw [g]
  rintro ⟨z,d⟩
  have g : G z = abovePoint a u := north_chart_inj d
  exact t ⟨z,by rw [Function.comp_apply,g];rfl⟩

theorem free_perturb (p : Continuous G) (h : Dense (range (Prod.fst ∘ G))ᶜ)
    {a : Space} (d : a ∉ range G) :
    ∃ b : Space, JoinedIn (range G)ᶜ a b ∧ b.1 ∉ range (Prod.fst ∘ G) := by
  obtain ⟨r,t,l⟩ := Metric.mem_nhds_iff.mp
    ((isCompact_range p).isClosed.isOpen_compl.mem_nhds d)
  obtain ⟨x,g,b⟩ := Metric.dense_iff.mp h a.1 r t
  have e : (x,a.2) ∈ Metric.ball a r := by
    simpa [Metric.mem_ball,Prod.dist_eq,t] using g
  have u := Metric.mem_ball_self (x:=a) t
  exact ⟨_,(((convex_ball a r).isPathConnected ⟨a,u⟩).joinedIn _ u _ e).mono l,b⟩

theorem free_join (p : Continuous G) (h : Dense (range (Prod.fst ∘ G))ᶜ)
    (d : x ∈ freeSpace G) : JoinedIn (freeSpace G) x Brown.north := by
  by_cases m : x = Brown.north
  · subst x
    exact .refl d
  let a := Brown.projectPt x
  have e : Brown.embedPt a = x := Brown.embed_project _ m
  have w : a ∉ range G := by
    rintro ⟨z,h⟩
    exact d ⟨z,(congrArg Brown.embedPt h).trans e⟩
  obtain ⟨b,t,u⟩ := free_perturb p h w
  have f : Brown.embedPt '' (range G)ᶜ ⊆ freeSpace G := by
    rintro _ ⟨y,c,rfl⟩ ⟨z,g⟩
    exact c ⟨z,north_chart_inj g⟩
  have v := ((t.map north_chart.continuousOn).mono f).trans (vertical_path u)
  rwa [e] at v

theorem Drawn.free (h : Drawn G D) (d : x ∈ freeSpace G) :
    JoinedIn (freeSpace G) Brown.north x :=
  (free_join h.cont (h.regular.dense h.cont) d).symm

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
