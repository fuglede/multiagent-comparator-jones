import ArborescentTopology.FixedTriple

/-!
# Unit triples as indecomposable cover groups and counting nonempty components
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Reduced Redraw Assembly Jones.Arborescent.Tree

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {A B : Set Ball}
    {x y z : Expr} {C : Set Ball}
    {ρ : Marks} {s : Jones.Arborescent.Tree.Presentation} {p : Picture s}

theorem fixed_frame {v : Vertex} {f : Frame v} (d : BranchMap r τ K)
    (j : Standard τ) (a : Placed join x A) (b : Placed join y B)
    (c : Placed join z C) (u : x.box) (r : y.box) (w : z.box)
    (e : f.a.x = orient z.vec) (g : f.b.x = orient x.vec) (o : f.c.x = orient y.vec)
    (l : 2 ≤ v.a) (m : 2 ≤ v.b) (n : 2 ≤ v.c)
    (t : Ambient K (Three.round '' numerator (join A B) C)) : FixedLoops W := by
  obtain ⟨L,α⟩ := axial_cap (Primitive.of_pair f.b.unit)
  obtain ⟨M,β⟩ := axial_cap (Primitive.of_pair f.c.unit)
  obtain ⟨N,γ⟩ := axial_cap (Primitive.of_pair f.a.unit)
  rw [Extremal.rational a u g,Extremal.rational b r o,Extremal.rational c w e] at t
  obtain ⟨_,h,_⟩ := presented_cover (horizontal_sum L.cover M.cover) N.cover t
  obtain ⟨E,_⟩ := Comparison.unique d h j ((α.sum β).close γ)
  rw [f.denoms.1] at l
  rw [f.denoms.2.1] at m
  rw [f.denoms.2.2] at n
  exact (fixed_triple L.profile M.profile N.profile (by rw [← f.wa];exact f.a.unit)
    (by omega) (by omega) (by omega)).move E

def components : Jones.Arborescent.Tree.Presentation → ℕ
  | .empty => 0
  | .single _ | .split .. => 1
  | .sum s t => components s + components t

theorem components_zero : components s = 0 ↔ s.trivial := by
  induction s with
  | empty => exact iff_true_intro rfl
  | single | split => exact iff_false_intro one_ne_zero
  | sum _ _ l r => exact Nat.add_eq_zero_iff.trans (and_congr l r)

theorem no_components (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B) :
    components s = 0 ↔ Unknotted (Three.round '' numerator A B) := by
  rw [components_zero]
  refine ⟨fun h => circle_sound (Moves.from_trace t h) _ _ a b,?_⟩
  intro u
  obtain ⟨P,_⟩ := draw_presentation a b
  exact simple_trace t a b ((simple_iff P).mpr u) (Screen.ambient_refl _)

theorem fixed_unknot (d : BranchMap r τ K) (j : Standard τ) (h : Unknotted K) : FixedLoops W := by
  have := Graph.simple_of_round (Comparison.sphere_of_unknot d j h)
  intro x F inst f _
  exact ⟨false,1,fun g => by rw [Subsingleton.elim g 1,map_one];exact one_in _ _⟩

end Jones.Arborescent.Pillow.Geometry.Direct
