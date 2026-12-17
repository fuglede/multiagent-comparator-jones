import ArborescentTopology.PrimeTrace

/-!
# Intrinsic criteria for zero, one or several nonempty components of a Conway reduction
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

def FreelyIndecomposable (G : Type) [Group G] :=
  ∀ {A B : Type} [Group A] [Group B], FreeJoin A B G → Subsingleton A ∨ Subsingleton B

theorem composite_splits (P : Diagram.Presentation K) (d : BranchMap r τ K)
    (j : Standard τ) (u : PresentedComposite K) (w : W) :
    ¬ FreelyIndecomposable (FundamentalGroup W w) := by
  intro t
  obtain ⟨A,B,a,b,m,⟨L⟩,⟨R⟩,v,h⟩ := u
  obtain ⟨_,_,_,f,_,k⟩ := standard_cover L
  obtain ⟨_,_,_,g,_,l⟩ := standard_cover R
  have := (cover_local L).2.2
  obtain ⟨x⟩ := this.nonempty
  have := (cover_local R).2.2
  obtain ⟨y⟩ := this.nonempty
  obtain ⟨J⟩ := product_of_cut a b m d j (Graph.cover_extension_of_presentation P d j)
    f k g l x y w
  exact (t J).elim (fun i => v ((Graph.cover_simple_iff L f k).mp (simple_at i)))
    (fun i => h ((Graph.cover_simple_iff R g l).mp (simple_at i)))

theorem components_criterion (P : Diagram.Presentation K) (d : BranchMap r τ K)
    (j : Standard τ) (w : W) (t : Trace ρ P.left.raw P.right.raw p) :
    (components s = 0 ↔ Unknotted K) ∧ (components s = 1 ↔ PresentedPrime K) ∧
    (1 < components s ↔ PresentedComposite K) ∧ (components s ≤ 1 ↔ FixedLoops W) ∧
    (components s ≤ 1 ↔ FreelyIndecomposable (FundamentalGroup W w)) := by
  have e := components_zero.trans (reduction_iff P t)
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  have v := component_test t a b
    (P.realizes.trans ((numerator_relative l r).symm.transport Three.round)) d j
  have c : 1 < components s ↔ PresentedComposite K := by
    rcases v with ⟨n,h⟩|⟨n,h⟩
    · exact iff_of_false (by omega) (fun u => not_fixed d j u h)
    exact iff_of_true n h
  have f : components s ≤ 1 ↔ FixedLoops W := by
    rcases v with ⟨n,h⟩|⟨n,h⟩
    · exact iff_of_true n h
    exact iff_of_false (by omega) (not_fixed d j h)
  refine ⟨e,?_,c,f,?_⟩
  · constructor
    · intro k
      exact prime_of_fixed d j (f.mp (by omega)) (fun h => by have := e.mpr h;omega)
    intro k
    have := mt e.mp k.1
    have := mt (c.trans (composite_iff k.1)).mp (not_not.mpr k)
    omega
  constructor
  · intro l A B i k J
    exact FixesFactor.indecomposable (f.mp l w) J
  intro u
  exact le_of_not_gt fun h => composite_splits P d j (c.mp h) w u

theorem prime_cover_iff (P : Diagram.Presentation K) (d : BranchMap r τ K)
    (j : Standard τ) (w : W) (i : IsConnected K) (u : V.UnitVal (Raw.Laurent.value P.coefficients)) :
    PresentedPrime K ↔ Nontrivial (FundamentalGroup W w) ∧
      FreelyIndecomposable (FundamentalGroup W w) := by
  obtain ⟨s,p,t,_⟩ := Screen.reduction_bound P i u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  obtain ⟨e,k,_,_,f⟩ := components_criterion P d j w t
  have := cover_paths P d j
  constructor
  · intro h
    refine ⟨?_,f.mp (le_of_eq (k.mpr h))⟩
    exact not_subsingleton_iff_nontrivial.mp fun v =>
      h.1 ((Graph.cover_simple_iff P d j).mp (simple_at v))
  rintro ⟨v,g⟩
  have n : components s ≠ 0 := by
    intro h
    have := (Graph.cover_simple_iff P d j).mpr (e.mp h)
    exact not_subsingleton_iff_nontrivial.mpr v inferInstance
  exact k.mp (le_antisymm (f.mpr g) (Nat.one_le_iff_ne_zero.mpr n))

end Jones.Arborescent.Pillow.Geometry.Direct
