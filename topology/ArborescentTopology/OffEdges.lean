import ArborescentTopology.OffSquare

/-!
# Boundary transport specified by four edge transitions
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

open scoped Classical

variable {x : Tile} {i j : Bool}


structure Edges (G : Type) where
  l : G
  r : G
  b : G
  t : G

namespace Edges

variable (E : Edges G)

def jump (x : Tile) : G :=
  if x.1 = 0 then E.l else if x.1 = 1 then E.r else
  if x.2 = 0 then E.b else if x.2 = 1 then E.t else 1

def read (i : Bool) (x : Tile) : G := if i then E.jump x else 1

def Yields (a : Cochain Boundary G) :=
  ∀ i, Trivial tips (pull a (panel i)) (E.read i)

theorem jump_near (h : x ∉ tips) :
    ∀ᶠ y in 𝓝 x, y ∈ border → E.jump y = E.jump x := by
  have t {p : I} (v : I) : ∀ᶠ y in 𝓝 p, y = v → p = v := by
    by_cases q : p = v
    · exact Eventually.of_forall fun _ _ => q
    exact (eventually_ne_nhds q).mono fun _ q e => (q e).elim
  filter_upwards [continuous_fst.continuousAt.eventually (t 0),
    continuous_fst.continuousAt.eventually (t 1),continuous_snd.continuousAt.eventually (t 0),
    continuous_snd.continuousAt.eventually (t 1)] with y a b c d
  intro k
  rw [border_iff] at k
  change ¬((x.1 = 0 ∨ x.1 = 1) ∧ (x.2 = 0 ∨ x.2 = 1)) at h
  unfold jump
  grind

theorem exists_transport : ∃ a : Cochain Boundary G, Away corners a ∧ E.Yields a := by
  let L := coboundary (E.read false)
  let R := coboundary (E.read true)
  have m : Match ((panel true ∘ (Subtype.val : border → Tile)) ⁻¹' corners)
      (pull L Subtype.val) (pull R Subtype.val) := by
    intro x h
    have t : x.val ∉ tips := fun e => h (tips_iff.mpr e)
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (E.jump_near t)] with y b
    change E.read false y.val * (E.read false x.val)⁻¹ =
      E.read true y.val * (E.read true x.val)⁻¹
    simp [read,b y.prop]
  have := border_compact
  obtain ⟨a,t,v,w⟩ := sew panel_joint panel_spans continuous_subtype_val
    continuous_subtype_val Subtype.val_injective corners_closed (exact_away (E.read false) _)
    (exact_away (E.read true) _) m
  have p (i) : panel i ⁻¹' corners = tips := Set.ext fun _ => tips_iff
  rw [p] at v w
  refine ⟨a,t,fun i => ?_⟩
  have b : Trivial tips (coboundary (E.read i)) (E.read i) := fun _ _ => exact_at _ _
  apply b.of_match
  cases i
  · exact v
  exact w

end Edges

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
