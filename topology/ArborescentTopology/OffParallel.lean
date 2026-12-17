import ArborescentTopology.SpanningSum

/-!
# Extending a constant surviving edge value across the pushed-in arcs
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

variable {E : Edges G} {a : Cochain Boundary G} {v : V}

theorem lines_closed (t : IsClosed (slope v)) : IsClosed (lines v) := by
  have b : lines v = pt Patch.half ⁻¹' slope v := by
    ext x
    rw [Set.mem_preimage,slope_pt]
    exact ⟨fun h => .inl ⟨rfl,h⟩,fun h => h.elim And.right (fun k => edge_tip _ k.2)⟩
  rw [b]
  exact t.preimage (pt_continuous.comp (continuous_const.prodMk continuous_id))

theorem Edges.parallel (u : E.Yields a) (t : IsClosed (slope v))
    (l : G) (w : ∀ x ∈ border, panel true x ∉ lines v → E.jump x = l) :
    ∃ f, Trivial (lines v) a f := by
  let f := Function.extend (panel true) E.jump (fun _ => l)
  have p (x) : f (panel true x) = E.jump x := (panel_embed true).injective.extend_apply _ _ _
  have q (x) (k : panel false x ∉ lines v) : f (panel false x) = l := by
    by_cases b : ∃ y, panel true y = panel false x
    · obtain ⟨y,e⟩ := b
      obtain ⟨rfl,h⟩ := panel_eq.mp e
      rw [← e,p,w y (h.resolve_left (by decide)) (e.symm ▸ k)]
    exact Function.extend_apply' _ _ _ b
  refine ⟨f,fun z h => ?_⟩
  apply across panel_joint panel_spans
  · rintro x rfl
    have r := mt (tips_iff (i := false) (x := x)).mpr (fun j => h (edge_tip v j))
    filter_upwards [u false x r,(panel_cont false).continuousAt.eventually
      ((lines_closed t).isOpen_compl.mem_nhds h)] with y d e
    change a (panel false x) (panel false y) * 1 = 1 at d
    rw [mul_one] at d
    rw [q x h,q y e,d,one_mul]
  rintro x rfl
  have r := mt (tips_iff (i := true) (x := x)).mpr (fun j => h (edge_tip v j))
  filter_upwards [u true x r] with y d
  rw [p,p]
  exact d

theorem Edges.fill_parallel (E : Edges G) (t : IsClosed (slope v))
    (l : G) (w : ∀ x ∈ border, panel true x ∉ lines v → E.jump x = l) :
    ∃ c, Filled (slope v) E c := by
  obtain ⟨a,b,u⟩ := E.exists_transport
  obtain ⟨f,h⟩ := Edges.parallel u t l w
  obtain ⟨c,m,r⟩ := over_slope t b h
  exact ⟨c,t,slope_boundary _,m,u.of_match r⟩

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
