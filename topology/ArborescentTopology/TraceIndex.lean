import ArborescentTopology.CombineFactors

/-!
# Indexing the nonempty components of a reduction by their cover groups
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

abbrev Forest := Jones.Arborescent.Tree.Presentation

def Component : Forest → Type
  | .empty => Empty
  | .single _ | .split .. => Unit
  | .sum l r => Component l ⊕ Component r

def atComponent : (s : Forest) → Component s → Forest
  | .empty => Empty.elim
  | .single v => fun _ => .single v
  | .split x y => fun _ => .split x y
  | .sum l r => Sum.elim (atComponent l) (atComponent r)

theorem one_component (s : Forest) (i : Component s) : components (atComponent s i) = 1 := by
  induction s with
  | empty => exact Empty.elim i
  | single | split => rfl
  | sum l r a b =>
    cases i with
    | inl x => exact a x
    | inr y => exact b y

theorem finite_components (s : Forest) : Finite (Component s) := by
  induction s with
  | empty | single | split => rw [Component];infer_instance
  | sum l r a b =>
    rw [Component]
    infer_instance

theorem card_components (s : Forest) : Nat.card (Component s) = components s := by
  induction s with
  | empty | single | split => simp [Component,components]
  | sum l r a b =>
    have := finite_components l
    have := finite_components r
    rw [Component,Nat.card_sum,a,b,components]

def Realized (G : Type) [Group G] (s : Forest) :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
    (K : Set RoundThree) (r : W → RoundThree) (τ : W → W) (w : W)
    (ρ : Marks) (p : Picture s) (x y : Expr) (A B : Set Ball),
    BranchMap r τ K ∧ Standard τ ∧ Placed join x A ∧ Placed join y B ∧
    Ambient K (Three.round '' numerator A B) ∧ Trace ρ x y p ∧
    Nonempty (G ≃* FundamentalGroup W w)

def ComponentGroups (G : Type) [Group G] (s : Forest) :=
  ∃ D : Family G (Component s), ∀ i, Realized (D.part i).carrier (atComponent s i)

variable {G H L : Type} [Group G] [Group H] [Group L] {s' : Forest}

theorem ComponentGroups.join (f : ComponentGroups G s) (g : ComponentGroups H s')
    (J : FreeJoin G H L) : ComponentGroups L (.sum s s') := by
  obtain ⟨D,a⟩ := f
  obtain ⟨E,b⟩ := g
  refine ⟨D.join E J,?_⟩
  rintro (i|i)
  · exact a i
  exact b i

theorem ComponentGroups.matching (f : ComponentGroups G s) (g : ComponentGroups H s')
    (e : G ≃* H) :
    ∃ b : Component s ≃ Component s', ∀ i, ∃ (T : Type) (_ : Group T),
      Realized T (atComponent s i) ∧ Realized T (atComponent s' (b i)) := by
  obtain ⟨D,a⟩ := f
  obtain ⟨E,c⟩ := g
  obtain ⟨k,l⟩ := D.invariant E e
  refine ⟨k,fun i => ⟨_,_,a i,?_⟩⟩
  obtain ⟨W,_,_,_,K,r,τ,w,ρ,p,x,y,A,B,d,j,f,g,m,t,⟨u⟩⟩ := c (k i)
  exact ⟨W,_,inferInstance,inferInstance,K,r,τ,w,ρ,p,x,y,A,B,d,j,f,g,m,t,⟨(l i).some.trans u⟩⟩

end Jones.Arborescent.Pillow.Geometry.Direct
