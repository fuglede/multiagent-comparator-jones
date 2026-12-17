import ArborescentTopology.OffShell

/-!
# Extending a boundary representation across a rational tangle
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


def ExtendsOver (A : Set Ball) (a : Cochain Boundary G) :=
  ∃ c : Cochain Ball G, Away A c ∧ Match corners a (pull c (pt 1))

theorem over_slope {a : Cochain Boundary G} {v : V} (k : IsClosed (slope v))
    (h : Away corners a) {f} (t : Trivial (lines v) a f) :
    ExtendsOver (slope v) a := by
  let F := Function.extend skin f (fun _ => 1)
  have e (p) : F (skin p) = f p := skin_inj.extend_apply _ _ _
  let b := pull a (Prod.snd : I × Boundary → Boundary)
  have r : Away (shell ⁻¹' slope v) b := by
    apply h.restrict continuous_snd
    exact fun y u p => u ((slope_pt ..).mpr (.inr ⟨outer_level _,p⟩))
  let m := fun p : Boundary => ((0:I),p)
  have d : Match ((shell ∘ m) ⁻¹' slope v) (pull (coboundary F) skin) (pull b m) := by
    intro x w
    have q : x ∉ lines v := by
      intro hx
      apply w
      rw [Set.mem_preimage,Function.comp_apply,shell,show (m x).1 = 0 from rfl,
        show SumBall.scale true 0 = half by ext;norm_num [SumBall.scale,bit,half]]
      exact (slope_pt ..).mpr (.inl ⟨rfl,hx⟩)
    filter_upwards [t x q] with y u
    change F (skin y) * (F (skin x))⁻¹ = a x y
    rw [e,e,← u,mul_inv_cancel_right]
  have : CompactSpace Core := isCompact_iff_compactSpace.mp (inner_compact half)
  obtain ⟨c,l,_,g⟩ := sew outside_joint outside_spans skin_cont
    (continuous_const.prodMk continuous_id) (fun _ _ q => congrArg Prod.snd q)
    k (exact_away F _) r d
  refine ⟨c,l,?_⟩
  let j := fun p : Boundary => ((1:I),p)
  have s (p) : shell (j p) = pt 1 p := by
    change pt (SumBall.scale true 1) p = _
    rw [show SumBall.scale true 1 = 1 by ext;norm_num [SumBall.scale,bit]]
  have u := g.restrict (show Continuous j from continuous_const.prodMk continuous_id)
    (U := corners) (by intro y hy;rw [Set.mem_preimage,s,slope_boundary];exact hy)
  change Match corners a (pull c (shell ∘ j)) at u
  rwa [show shell ∘ j = pt 1 from funext s] at u

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
