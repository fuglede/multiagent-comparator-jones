import ArborescentTopology.TraversalArrows

/-!
# The induced arrows agree with the endpoints of every tangle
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

open LocalCrossing

variable {K L M : Set RoundThree} {u : Angle ≃ₜ K} {x y : RoundThree}
variable {a b : Ball → RoundThree}

def Arrows (u : Angle ≃ₜ K) (a : Ball → RoundThree) (V : Set Ball) (f : Flow) :=
  ∀ z, Enters u (a '' V) (a (corner z)) (f.arrow z)

theorem basic_arrows {wiring : Wiring} (p : Wired V wiring) (m : a '' V ⊆ K) (t : IsEmbedding a)
    (u : Angle ≃ₜ K) : ∃ f, Arrows u a V f ∧ wiring.fits f := by
  have H := WiredAt.image p t.continuous t.injective
  cases wiring <;> unfold WiredAt at H
  · obtain ⟨A,B,U,W,_,e⟩ := H
    rw [← e] at m
    obtain ⟨r,c,d⟩ := arc_arrows U (subset_union_left.trans m) u
    obtain ⟨s,j,k⟩ := arc_arrows W (subset_union_right.trans m) u
    refine ⟨((r,s),(!r,!s)),?_,rfl⟩
    unfold Arrows
    rw [← e]
    rintro ⟨(_|_),(_|_)⟩
    · exact c.mono subset_union_left
    · exact j.mono subset_union_right
    · exact d.mono subset_union_left
    exact k.mono subset_union_right
  · obtain ⟨A,B,U,W,_,e⟩ := H
    rw [← e] at m
    obtain ⟨r,c,d⟩ := arc_arrows U (subset_union_left.trans m) u
    obtain ⟨s,j,k⟩ := arc_arrows W (subset_union_right.trans m) u
    refine ⟨((r,!r),(s,!s)),?_,by cases r <;> cases s <;> decide⟩
    unfold Arrows
    rw [← e]
    rintro ⟨(_|_),(_|_)⟩
    · exact c.mono subset_union_left
    · exact d.mono subset_union_left
    · exact j.mono subset_union_right
    exact k.mono subset_union_right
  · obtain ⟨A,B,U,W,_,e⟩ := H
    rw [← e] at m
    obtain ⟨r,c,d⟩ := arc_arrows U (subset_union_left.trans m) u
    obtain ⟨s,j,k⟩ := arc_arrows W (subset_union_right.trans m) u
    refine ⟨((r,s),(!s,!r)),?_,rfl⟩
    unfold Arrows
    rw [← e]
    rintro ⟨(_|_),(_|_)⟩
    · exact c.mono subset_union_left
    · exact j.mono subset_union_right
    · exact k.mono subset_union_right
    exact d.mono subset_union_left
  exact H.elim

theorem wired_image {p : Wiring} (t : Wired V p) (h : Relative V W) : Wired W p := by
  obtain ⟨H,_,k,rfl⟩ := h
  have d : H.atTime 1 ∘ corner = corner := funext fun _ => k 1 _
  have j := WiredAt.image t (H.atTime 1).continuous (H.atTime 1).injective
  rw [d] at j
  exact j

theorem Faces.finite (h : Faces a b) (p : Relative d.realize V) (q : Relative e.realize W) :
    (a '' V ∩ b '' W).Finite :=
  ((finite_range corner).image a).subset
    ((h.overlap (keeps_ports p) (keeps_ports q)).trans inter_subset_left)

theorem Faces.after {j k : Ball → Ball} (h : Faces j k) (p : IsEmbedding a) :
    Faces (a ∘ j) (a ∘ k) := fun x y e => h x y (p.injective e)

variable {r s : Flow}

theorem Arrows.incompatible (h : Arrows u a V r) (q : Arrows u b W s)
    (t : Faces a b) (p : Relative d.realize V) (v : Relative e.realize W)
    (z w) (j : a (corner z) = b (corner w)) :
    s.arrow w = !(r.arrow z) :=
  (h z).opposite (j.symm ▸ q w) (t.finite p v)

theorem Arrows.relabel {j : Ball → Ball} {z : Port → Port} (h : Arrows u (a ∘ j) V r)
    (x : ∀ t, j (corner t) = corner (z t)) (p : Function.Surjective z)
    (v : ∀ t, r.arrow t = s.arrow (z t)) : Arrows u a (j '' V) s := by
  intro t
  obtain ⟨w,rfl⟩ := p t
  have k := h w
  rw [image_comp,Function.comp_apply,x,v] at k
  exact k

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
